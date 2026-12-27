import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084087873) (lf 108862657576996) (lf 57349)) (node (lf 319523) (lf 837756401438113822) (lf 319523) (lf 319523)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 15369789637) (lf 846761396367736840) (lf 15369789637) (lf 15369789637))) (node (node (lf 1171595) (lf 3326245) (lf 122059750096976) (lf 1171595)) (node (lf 11611185293) (lf 1026916381881040942) (lf 11611185293) (lf 11611185293)) (node (lf 6376005711) (lf 87964353036296) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 7674485122781442850828) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563219) (lf 3490133) (lf 2080563219) (lf 2080563219)) (node (lf 319511) (lf 1135024766928781398) (lf 319511) (lf 319511)) (node (lf 103367511432038389123694614) (lf 846775146571595802) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 8191075022739054264334) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117414157133615939724) (lf 11543863363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665309) (lf 8486457120597125791768) (lf 103916399665309) (lf 103916399665309)) (node (lf 105784551419033653416149022) (lf 16577593424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 87971265249306) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1138823) (lf 3195139) (lf 8781532987974186729532) (lf 1138823)) (node (lf 125906229436579) (lf 783718703467708456) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1135012670757371968) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1071944679626637320) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3473717) (lf 140752387571806) (lf 9961593105864873598982)) (node (lf 11745419407) (lf 1116999922052169780) (lf 11745419407) (lf 11745419407)) (node (lf 16040845519) (lf 1466376) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 8781370831999322030092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188949) (lf 3277151) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515577) (lf 1117018061242564708) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 12013797408) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 8781532962685419290638) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 954870333587488792) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 837761900137103400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161129118) (lf 16577822828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 114359544709146) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 114362363281476) (lf 1409392645)) (node (lf 2751782919) (lf 1135014319756378152) (lf 2751782919) (lf 2751782919)) (node (lf 876623) (lf 1008908578629353530) (lf 876623) (lf 876623)) (node (lf 136354878750888) (lf 13153894408) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 105564794618024) (lf 1135014320964337722) (lf 105564794618024) (lf 105564794618024)) (node (lf 14698586323) (lf 9395658764) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186193) (lf 8781541968785162420236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 1135043458626453624) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 12617932860) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 8707854072781503954958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104918) (lf 11544002699) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 1135006072613863476) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 846753699786227720) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985919) (lf 7674728328156437577760) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 114362497499206) (lf 2617319431)) (node (lf 1333096278779019272) (lf 125357413204068) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1925339) (lf 1035951067114553440) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 1071971067906097160) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10182981059645284720644) (lf 3457353) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 1135014321366990912) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 9529876494) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 7305577264003856629774) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 3449251) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 810742501127651352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510330736797) (lf 1112511166905303108) (lf 121510330736797) (lf 121510330736797)) (node (lf 17114816699) (lf 8191237155624174780436) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 125354795688036) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 1144031963566293078) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504023779) (lf 9529573384) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 130852622024736) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 141304358969569) (lf 8117504231320823922724) (lf 155655)) (node (lf 1017911383462019235) (lf 1008893187278503966) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 125909316706469) (lf 10334978056) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 17985282052) (lf 3457321) (lf 8191345275000580702288) (lf 17985282052)) (node (lf 15906218125) (lf 1116999921649516590) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 135800692178952) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 7674512144379207122956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 123154631360608) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951430) (lf 936847139119169562) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564565) (lf 90169483231246) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 85772108062744) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 9298167903037351002136) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862875) (lf 1062963873282097232) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 7231970438291049119770) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1204363) (lf 3326211) (lf 120958896275516) (lf 1204363)) (node (lf 125906229502117) (lf 864783496760524840) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442498) (lf 1135030262943416416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15504007367) (lf 11006148616) (lf 15504007367) (lf 15504007367))) (node (node (lf 1171597) (lf 3408183) (lf 9445732885811436437596) (lf 1171597)) (node (lf 16040452239) (lf 878307492936286266) (lf 16040452239) (lf 16040452239)) (node (lf 6510223439) (lf 122052099334152) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332567638062) (lf 7231970430594467725324) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 1144039659006836836) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 882803944261713956) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 8191246159524894654478) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 98967590502452) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329693) (lf 16577839214) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 8781587012478017601562) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 8781587035567761784900) (lf 4630683653)) (node (lf 6912598055) (lf 102266125246522) (lf 6912598055) (lf 6912598055)) (node (lf 1486246157188972610) (lf 9150593972437638709312) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1925227) (lf 1153029265336860680) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3506497) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 963877535526600768) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 990890333708189708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657395039200706640) (lf 8781587004781436207116) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1270046982769172498) (lf 3482023) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 1567320846489067610) (lf 990895284127760444) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615675) (lf 7231817312605183361044) (lf 8389615675) (lf 8389615675))) (node (node (lf 1318945) (lf 98966516621364) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 102265051283514) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474257) (lf 990868890009567240) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824415) (lf 8707745996286051516448) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764852231) (lf 3277083) (lf 9445669823322025230406) (lf 4764852231)) (node (lf 12416524453) (lf 136350985707640) (lf 12416524453) (lf 12416524453)) (node (lf 14027432133) (lf 9298276029010826690656) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930661) (lf 15838576648) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1026937272601968724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 990890333842407438) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023635) (lf 8707529813608332689422) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186381) (lf 3219847) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 1026915283241828376) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 1112519962998456388) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 7674737328758622568468) (lf 2072701) (lf 2072701))) (node (node (lf 10805813401) (lf 10469900355) (lf 10805813401) (lf 10805813401)) (node (lf 12953575613) (lf 1135032460892930148) (lf 12953575613) (lf 12953575613)) (node (lf 15772442787) (lf 1071934784021839880) (lf 15772442787) (lf 15772442787)) (node (lf 70927023743073) (lf 8781650066171335786528) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 141304224751809) (lf 120957285662756) (lf 548883)) (node (lf 55528894308389) (lf 86870747643934) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778691653) (lf 9371954888128416448552) (lf 6778691653) (lf 6778691653)) (node (lf 16443547845) (lf 1071941381091704840) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3244331) (lf 8781650092559614853200) (lf 95118293049477)) (node (lf 130304812884109) (lf 878304193998700596) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 135802839924744) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574827) (lf 84671790792716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546503) (lf 3178845) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 1117015865977405536) (lf 1466535) (lf 1466535)) (node (lf 9076798001593970114710) (lf 990890334647713818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 103363622961166) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 94568201674776) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557073053) (lf 837756402578964510) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025097375) (lf 1112519963803762768) (lf 123710025097375) (lf 123710025097375)) (node (lf 139105067049149) (lf 107762474844186) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3383707) (lf 140750105870396) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1008898684836642856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 1144050656337707128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 882808885621522440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027071629) (lf 3522871) (lf 14027071629) (lf 14027071629)) (node (lf 12953444525) (lf 1008913531397734458) (lf 12953444525) (lf 12953444525)) (node (lf 15101206735) (lf 130853897093128) (lf 15101206735) (lf 15101206735)) (node (lf 1144045712696983758) (lf 7674728317161321299980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954929301) (lf 3408231) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 1144040762276560998) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 11006271524) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 8117504219226196017166) (lf 2023639) (lf 2023639))) (node (node (lf 122606218076311) (lf 1116999920173121560) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 11544002672) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 1071977669606621276) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 129752707727386) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221601413) (lf 3227925) (lf 130855037943876) (lf 13221601413)) (node (lf 11745419399) (lf 107215270019136) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 1135012667536048192) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 999907975236206600) (lf 8255299691) (lf 8255299691))) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1026926277485690944) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1112519959240359948) (lf 64327672045637) (lf 64327672045637)) (node (lf 974931) (lf 129751768203276) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 864776900563173400) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218715) (lf 1112497972765573188) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 87970862596116) (lf 8255266875) (lf 8255266875))) (node (node (lf 53330676293657) (lf 105563586388032) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 1026926278626541632) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 666610811518697480) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 108862389141536) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 130855172161606) (lf 11208351879)) (node (lf 3959808035) (lf 139649520590974) (lf 3959808035) (lf 3959808035)) (node (lf 14832738501) (lf 1144050653250650224) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441399517284) (lf 1062970465587003400) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230220957885309074) (lf 3178833) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 116561319690324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 936847138716516372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859795) (lf 7305604285601620901902) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682645) (lf 3539325) (lf 121506840682645) (lf 121506840682645)) (node (lf 1423172670715281460) (lf 1144008873553674264) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1826911) (lf 16577511494) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 8117504222524730900500) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15100813469) (lf 138548935221372) (lf 15100813469) (lf 15100813469)) (node (lf 12953559201) (lf 1144050655263965304) (lf 12953559201) (lf 12953559201)) (node (lf 59930162520101) (lf 882786895388639240) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590881) (lf 7305793448880598712356) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138821) (lf 1157564759124213952) (lf 140748495257636) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1135014319085289502) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 1135006073687605300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 134706081079461) (lf 10737680392) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1215997190170861574) (lf 3408175) (lf 130856648556636) (lf 1215997190170861574)) (node (lf 7449468967) (lf 1008913530995081268) (lf 7449468967) (lf 7449468967)) (node (lf 14027448463) (lf 135802974158856) (lf 14027448463) (lf 14027448463)) (node (lf 69826572574799) (lf 7305631306099873546252) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 18143619768341) (lf 3293533) (lf 18143619768341) (lf 18143619768341)) (node (lf 2023615) (lf 1144037463741677664) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 1153019921233346586) (lf 8255152219) (lf 8255152219)) (node (lf 16980549845) (lf 7674728318260832927758) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 864774700667502616) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 1008893188419354654) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699612319) (lf 14899142750) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 7674737332057157451802) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3195149) (lf 8191246189211708604484) (lf 872488965)) (node (lf 8412526040113757855876) (lf 92368305782824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436383241) (lf 864790092018352180) (lf 5436383241) (lf 5436383241)) (node (lf 15504023721) (lf 999902477677985800) (lf 15504023721) (lf 15504023721))) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 12953428137) (lf 107214866874426) (lf 12953428137) (lf 12953428137)) (node (lf 5839167571) (lf 806229005090111500) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712428351662) (lf 8781532961585907662860) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 828750302635278484) (lf 3260781) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 138551552344176) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 999897534573559844) (lf 16846119067) (lf 16846119067)) (node (lf 1693423836756623416) (lf 122055320911886) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 122606218043535) (lf 86871888715806) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 837768497206870068) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 666609712007053320) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634616894) (lf 7231862355198526914592) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 882795696851353733) (lf 3375385) (lf 8781641078763290329156) (lf 882795696851353733)) (node (lf 22542605918217) (lf 123156846174304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925327) (lf 9372081002112122585152) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 13959299080) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182836929063844724740) (lf 3342661) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 107215269527616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 1112496869630050318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 679987) (lf 8707854071681992327180) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 85772108431384) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 13154312260) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 7305793440084505690132) (lf 16980599003) (lf 16980599003))) (node (node (lf 1297089473536073752) (lf 117658214293590) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 70922862567457) (lf 1008922875233304660) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153045214564843680) (lf 846754799297871880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 9445669802431304302624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 891803995751956615) (lf 3326241) (lf 8781641079862801956934) (lf 891803995751956615)) (node (lf 163834346553390) (lf 878304193596047406) (lf 163834346553390) (lf 163834346553390)) (node (lf 14832738445) (lf 98415686025224) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 1071978764487606280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910035) (lf 3293521) (lf 1677910035) (lf 1677910035)) (node (lf 417831) (lf 1026938372113596502) (lf 417831) (lf 417831)) (node (lf 52232641372183) (lf 16577101844) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 6936696425724523053070) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730837) (lf 3473791) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 7822284261949826400280) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 1071965574978715718) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727329366077) (lf 122055723565076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075617) (lf 756691608145297438) (lf 15101075617) (lf 15101075617)) (node (lf 17248559265) (lf 864777997390446622) (lf 17248559265) (lf 17248559265)) (node (lf 59930162274341) (lf 999880487445102600) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 8191237164420267802660) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 155653) (lf 141304359002361) (lf 8191246171619522560036) (lf 155653)) (node (lf 811043) (lf 864777999202385950) (lf 811043) (lf 811043)) (node (lf 680003) (lf 6862999535715749363752) (lf 680003) (lf 680003)) (node (lf 15369789605) (lf 882790193923571720) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3375401) (lf 129756331606096) (lf 1269899)) (node (lf 15906218149) (lf 1026927929101942830) (lf 15906218149) (lf 15906218149)) (node (lf 7449747535) (lf 98417028366344) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 78074720927756) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1144031966183538774) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631495) (lf 882803943590625306) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 7231862345302922264590) (lf 8389566565) (lf 8389566565))) (node (node (lf 8117414155484147122316) (lf 125353654517827) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021045) (lf 954846691403137048) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 990906279244038224) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672121417788) (lf 7231862351899992031258) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204359) (lf 3227907) (lf 9445615774628938547260) (lf 1204359)) (node (lf 99517413531813) (lf 878297596123529256) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 116559776186452) (lf 6912925767) (lf 6912925767)) (node (lf 13208400242012121219110) (lf 1153009474127265800) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11745353871) (lf 3506485) (lf 130857722298476) (lf 11745353871)) (node (lf 16040452263) (lf 1135014320561684532) (lf 16040452263) (lf 16040452263)) (node (lf 14966972559) (lf 974856) (lf 14966972559) (lf 14966972559)) (node (lf 69826438094895) (lf 7305649320498383061004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 3318163) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 1117018065000661092) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 10738393120) (lf 6107586587) (lf 6107586587)) (node (lf 991351) (lf 9445615749340171108366) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 1008889888743620632) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 1008898685977493544) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 15972810803) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 8117504225823265783834) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 8117504248913009967172) (lf 2483134469)) (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 1135009369001164858) (lf 745539) (lf 745539)) (node (lf 15436906664) (lf 999906875724562440) (lf 15436906664) (lf 15436906664))) (node (node (lf 5570256915) (lf 3408193) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 1144016569262653498) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 12013633548) (lf 14295916691) (lf 14295916691)) (node (lf 1657395039200723052) (lf 114358605185036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 32437673615379) (lf 3375473) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711622825) (lf 1144050654123114616) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 12617441340) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8707863079980758712334) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 11544002627) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 864793393506025530) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 891789696731021320) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887647) (lf 107762877497376) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 8117504250012521594950) (lf 4764803079)) (node (lf 11342766245) (lf 11543863408) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 1117015860944175200) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 1153035862406725640) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 1144019867797536832) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 12013649934) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 7674512145478718750734) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 3473785) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 864785696656195608) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 1062957276212330564) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 8707745989688981749780) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954585) (lf 125357413072996) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705601568) (lf 123155772211296) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772459235) (lf 990869989521211400) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808625) (lf 140748226822176) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 286727) (lf 141304358969537) (lf 8191291207615796346916) (lf 286727)) (node (lf 1351717) (lf 1026907585788018718) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8265006128515753967656) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 990876586591076360) (lf 16443613413) (lf 16443613413))) (node (node (lf 2195469) (lf 3522857) (lf 8707854109065387671632) (lf 2195469)) (node (lf 103915460010125) (lf 1135002772938129454) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 103366105989128) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413527748780) (lf 81373255860236) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893319) (lf 3490135) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 123152819290179) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951382) (lf 12013748250) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 8707601871202370748430) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 107212853936152) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 9371954879332323426328) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 1112518864292118608) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 103364428267546) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1335435) (lf 3416479) (lf 122058407919676) (lf 1335435)) (node (lf 125905692565637) (lf 878307491728326696) (lf 125905692565637) (lf 125905692565637)) (node (lf 963883583311200390) (lf 1144037462198173792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 999889283538255880) (lf 16040911047) (lf 16040911047))) (node (node (lf 1319055) (lf 3424567) (lf 8781713149551467921500) (lf 1319055)) (node (lf 131403384938639) (lf 954865384912748602) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 122057803939848) (lf 7583965263) (lf 7583965263)) (node (lf 110621361574202983892762670) (lf 103363488743436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 1144039662764933220) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 1112496871106445348) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 8707754993589701623822) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326799) (lf 83572212760600) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 102266125385786) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 17181335680) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345000124) (lf 9445669799132769419290) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 120959433146436) (lf 4630814725)) (node (lf 15503532199) (lf 107214867365946) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 9298167925027583557696) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 936857579513495560) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 1008911878976176192) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 999897532962947084) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 9445669791436188024844) (lf 974965) (lf 974965))) (node (node (lf 1270064574955216914) (lf 3539313) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 4228358203) (lf 711654513232298008) (lf 4228358203) (lf 4228358203)) (node (lf 1567320846287716436) (lf 1112510066856788028) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8523833451) (lf 84672327663636) (lf 8523833451) (lf 8523833451))) (node (node (lf 35736342749209) (lf 107214464581684) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1135009371148746810) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 999876089398525960) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204578824383) (lf 8781532972581023940640) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764917767) (lf 3293467) (lf 120959567364166) (lf 4764917767)) (node (lf 1384613) (lf 136352529481848) (lf 1384613) (lf 1384613)) (node (lf 14832771277) (lf 9372063005305799114848) (lf 14832771277) (lf 14832771277)) (node (lf 13429788193594314408036) (lf 15972810760) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 1026937276360065108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 846775146168942612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 8781316789903305113614) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230797) (lf 3375485) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 94568201453592) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 936857586157355078) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727732019293) (lf 108861583835156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677893785) (lf 13087506544) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575585) (lf 136349911810160) (lf 12953575585) (lf 12953575585)) (node (lf 8634112179769926238370) (lf 720657306387382280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 9445732852826087604256) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 122056797306916) (lf 548899)) (node (lf 10773132748219717271556) (lf 107212987826206) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953940565910645915652) (lf 837768498280611892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 1153006175592333320) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3309867) (lf 9445732879214366670928) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 878307492533633076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448519) (lf 108856349188104) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 8191048000041778364428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429708439) (lf 3195229) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 1135030264486920288) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 1062947928685772826) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 8781496933888400261134) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165839) (lf 94568201084952) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 864778000343236638) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862815) (lf 14765416540) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8191237158922709663770) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597603) (lf 3424519) (lf 7674737355146901635140) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1008913530189774888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436399685) (lf 1008901981559586862) (lf 5436399685) (lf 5436399685)) (node (lf 131407143297191) (lf 891816085010481160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1712269) (lf 3359035) (lf 1712269) (lf 1712269)) (node (lf 1433773) (lf 1026922978950807610) (lf 1433773) (lf 1433773)) (node (lf 15101206733) (lf 130849870561288) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 107761535320076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715631349909) (lf 3457383) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639529) (lf 136348770959472) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 12013830180) (lf 16846151899) (lf 16846151899)) (node (lf 1693423836756623476) (lf 8191291195521168441358) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 105014032031887) (lf 1134990678310223896) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 138550009102460) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 1062971569863491678) (lf 70925010313297) (lf 70925010313297)) (node (lf 2089087) (lf 130852219371546) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 140750642741316) (lf 11074183301)) (node (lf 15503581351) (lf 116559776407636) (lf 15503581351) (lf 15503581351)) (node (lf 1679499) (lf 1144019866925006912) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 1062958370958917640) (lf 909419) (lf 909419))) (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466515) (lf 1026927930309902400) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 1153057303689166860) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007699) (lf 130851279847436) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 3473779) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 954848893110747160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 936856486645727300) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255135803) (lf 7231862348601457147924) (lf 8255135803) (lf 8255135803))) (node (node (lf 1297071879269629976) (lf 107215269888064) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9371810785588751483038) (lf 105563586166848) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1013431976714698912) (lf 693632409685573640) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881521099733975230) (lf 114359947362336) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3178785) (lf 140750776959046) (lf 13355835527)) (node (lf 7181131823) (lf 139651064365182) (lf 7181131823) (lf 7181131823)) (node (lf 15906480325) (lf 1144052852273938544) (lf 15906480325) (lf 15906480325)) (node (lf 1639378441600868452) (lf 1071977664975962120) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7822230218758660702340) (lf 3211601) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 1117009268907638868) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 9932529684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 7674539167076483022862) (lf 1859763) (lf 1859763))) (node (node (lf 121508719763613) (lf 3359103) (lf 121508719763613) (lf 121508719763613)) (node (lf 1423205656265465914) (lf 8264952076524132401176) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332690034719) (lf 990900781685899334) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889492541) (lf 8191291198819703324692) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454621) (lf 138551552606332) (lf 123708011454621) (lf 123708011454621)) (node (lf 17248559293) (lf 837764099294576670) (lf 17248559293) (lf 17248559293)) (node (lf 55531981545509) (lf 891794094777597960) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590849) (lf 7674728330355460833316) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204357) (lf 1157564758855778496) (lf 7305793462074738245692) (lf 1204357)) (node (lf 10773348927599102173188) (lf 1144001176099864606) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878448541828) (lf 864793394579767354) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 990879885126008840) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1216014782356905990) (lf 3440943) (lf 140752253354076) (lf 1216014782356905990)) (node (lf 4228243471) (lf 1026919680415924276) (lf 4228243471) (lf 4228243471)) (node (lf 14966972615) (lf 114361222430728) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 7674566187574735667212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13745439023113) (lf 3342685) (lf 13745439023113) (lf 13745439023113)) (node (lf 1368215) (lf 1035953271707844708) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 846775146974248992) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882882575) (lf 864774695835664408) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 86871888494622) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 15838576691) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 108861986488346) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8707755023276515573828) (lf 1409359877)) (node (lf 1368103) (lf 107213658914856) (lf 1368103) (lf 1368103)) (node (lf 180325276237892) (lf 1008905280094470196) (lf 180325276237892) (lf 180325276237892)) (node (lf 16711999657) (lf 1071960072789655560) (lf 16711999657) (lf 16711999657))) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 1417385) (lf 1116994971498381370) (lf 1417385) (lf 1417385)) (node (lf 6107603027) (lf 806232303625043980) (lf 6107603027) (lf 6107603027)) (node (lf 70926084202605) (lf 7674737324360576057356) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 101165338640532) (lf 3309933) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 139647305891952) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1062947929356861476) (lf 1810525) (lf 1810525)) (node (lf 17249018101) (lf 129751902421006) (lf 17249018101) (lf 17249018101))) (node (node (lf 122608365592719) (lf 107212988186654) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 864790094971142196) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695248) (lf 693631310173929480) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457101795695841518534718) (lf 7674584212968361459744) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3408153) (lf 8781650085962545086532) (lf 1105927)) (node (lf 31338833158153) (lf 123156845822019) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 1008922872280514644) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 990906273405468680) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3162439) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 1116998270033264704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 891811142040076302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 8781641047976964751372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 3375481) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 1134992878205894680) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218701) (lf 16577495108) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 7674728321559367811092) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805829789) (lf 123155772432480) (lf 10805829789) (lf 10805829789)) (node (lf 70922862534689) (lf 116558702444628) (lf 70922862534689) (lf 70922862534689)) (node (lf 1153045214430625952) (lf 882783596853706760) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841401) (lf 120957017227296) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2751668233) (lf 3195173) (lf 8707863110767084290118) (lf 2751668233)) (node (lf 163834346553378) (lf 864786795295408174) (lf 163834346553378) (lf 163834346553378)) (node (lf 15906480269) (lf 98415820259336) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 1153043558988234760) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080579607) (lf 3342673) (lf 2080579607) (lf 2080579607)) (node (lf 417815) (lf 1026938375871692886) (lf 417815) (lf 417815)) (node (lf 12618104422856248672278) (lf 990890334245060628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 7231844330904412749838) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 3506559) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 864774698855563288) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364451359) (lf 13959299123) (lf 69825364451359) (lf 69825364451359)) (node (lf 68726792364093) (lf 129752305074196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8265006124671624773784) (lf 878294296917508126) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545760) (lf 1008893185466564638) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 64328208785445) (lf 1062930883167813640) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926621089889) (lf 8707745998485074772004) (lf 70926621089889) (lf 70926621089889)))))) (node (node (node (node (node (lf 286725) (lf 141304359002337) (lf 9445624768634053771300) (lf 286725)) (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 811075) (lf 7084360464600666636328) (lf 811075) (lf 811075)) (node (lf 130307497681093) (lf 891797393312530440) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1155085) (lf 3408169) (lf 130855843250256) (lf 1155085)) (node (lf 12684992653) (lf 1035935128356700206) (lf 12684992653) (lf 12684992653)) (node (lf 5436465167) (lf 90163376324616) (lf 5436465167) (lf 5436465167)) (node (lf 1067481769849749676) (lf 8190993956846249820172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515699) (lf 1026943869671735392) (lf 1515699) (lf 1515699)) (node (lf 118211661586583) (lf 891797393312735258) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 7305649321597894688782) (lf 8389566549) (lf 8389566549))) (node (node (lf 8117414157133615890572) (lf 9329049667) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 9298113859841822457880) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424395685918) (lf 999913472794427443) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792886373586534460) (lf 7674584209669826576410) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3293443) (lf 108864268189756) (lf 1335431)) (node (lf 125905692598437) (lf 878300894658461736) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 123156845953120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 882795691481792520) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13892837519) (lf 3522869) (lf 140753327095916) (lf 13892837519)) (node (lf 12819226767) (lf 1144021519816441908) (lf 12819226767) (lf 12819226767)) (node (lf 16040714383) (lf 2023432) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332567834702) (lf 7674584201973245181964) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 31338296188937) (lf 3342687) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639465) (lf 1135032459752079460) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 16577200160) (lf 8255135771) (lf 8255135771)) (node (lf 1040503) (lf 108861181181966) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 1008889885857701912) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 92369446633512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 15973376110) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 8191291202118238208026) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 8191291225207982391364) (lf 4630618117)) (node (lf 3154436131) (lf 95669055479854) (lf 3154436131) (lf 3154436131)) (node (lf 876611) (lf 954868681635692608) (lf 876611) (lf 876611)) (node (lf 16644882600) (lf 1062957271447273480) (lf 16644882600) (lf 16644882600))) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 1144021520219095098) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 9396215820) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662171728) (lf 8117504218126684389388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 50031738740763) (lf 3441009) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 1144050657881211000) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 16577429564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843072142) (lf 13087637660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 1008908581582143546) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 936825693675814920) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 8117450185926272122912) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 8191291226307494019142) (lf 1543626759)) (node (lf 11342766245) (lf 11543642179) (lf 11342766245) (lf 11342766245)) (node (lf 1925259) (lf 1135030259722092640) (lf 1925259) (lf 1925259)) (node (lf 68727060930667) (lf 14764703752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 1144021520621748288) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 9530433550) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 3539321) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 954857689203769368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 1071964470836232243) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 8781532965983954173972) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329823) (lf 126456924700774) (lf 12953329823) (lf 12953329823)) (node (lf 11806492703664705568800) (lf 1117015863360159840) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772475619) (lf 999877188910170120) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808609) (lf 8191345248612301635616) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 8707800041680603316260) (lf 548871)) (node (lf 29139809902627) (lf 1026927928028200990) (lf 29139809902627) (lf 29139809902627)) (node (lf 1859779) (lf 954855487496159272) (lf 1859779) (lf 1859779)) (node (lf 15906676933) (lf 999883785980035080) (lf 15906676933) (lf 15906676933))) (node (node (lf 17985282052) (lf 3162411) (lf 8781641085360360095824) (lf 17985282052)) (node (lf 130304812884133) (lf 1135014320159031342) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 135802302988296) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3539287) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 123158389456992) (lf 2023609) (lf 2023609)) (node (lf 1108003719927611542) (lf 10335739930) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 7231970431693979353102) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 711652313336627224) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138589) (lf 1143997876692451352) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 1071971067906097203) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 7305793443383040573466) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597579) (lf 3514795) (lf 129754989428796) (lf 1597579)) (node (lf 125906229436549) (lf 954870334661230632) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 136350985551984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 1062939679260966920) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712271) (lf 3473719) (lf 1712271) (lf 1712271)) (node (lf 131404458745999) (lf 954870335869190202) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096337) (lf 129754385448968) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485287) (lf 8781496932788888633356) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10330428900450345598984) (lf 3309923) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 126456924340326) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 891811143516471332) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 9445624756539425865742) (lf 2089207) (lf 2089207))) (node (node (lf 122608365609119) (lf 83570400452632) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 105564660269120) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 17180917879) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513899808129212) (lf 120956614574106) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 122058944790596) (lf 10000375941)) (node (lf 11745419427) (lf 105564660129856) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 9371954901322555981888) (lf 1679555) (lf 1679555)) (node (lf 8255283307) (lf 13288128520) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 1008911876090257472) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 1112511163147206668) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007733) (lf 120955675049996) (lf 1007733) (lf 1007733))) (node (node (lf 1270064576834289691) (lf 3359091) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124059) (lf 94568470216728) (lf 4094124059) (lf 4094124059)) (node (lf 1567320846489067604) (lf 999902483382517820) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 8523833435) (lf 7231844334202947633172) (lf 8523833435) (lf 8523833435))) (node (node (lf 53328528793625) (lf 102265051504698) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 954868684588482624) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 1062926485121237000) (lf 141302345474209) (lf 141302345474209)) (node (lf 140203773386943) (lf 9445615759235775758368) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 79187223900077411688054791) (lf 3326235) (lf 122059079008326) (lf 79187223900077411688054791)) (node (lf 12416524453) (lf 138550008963196) (lf 12416524453) (lf 12416524453)) (node (lf 15906513101) (lf 9372081019704308629600) (lf 15906513101) (lf 15906513101)) (node (lf 1639371844329750628) (lf 17180917768) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1035944475614822484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 882803943187972116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056403) (lf 5903651735997144842254) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730843) (lf 3391869) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 1116987275789402136) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 1112503470458011718) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727732019261) (lf 8191246162823429537812) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 123705863938201) (lf 136349911965816) (lf 123705863938201) (lf 123705863938201)) (node (lf 17248559295) (lf 138548935098480) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 738671705165299720) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 7231970443788607258660) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 9518817198302440767492) (lf 1157564759124410592) (lf 129753378816036) (lf 9518817198302440767492)) (node (lf 10773348927599102173218) (lf 1116999920575774750) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 864790096044884020) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 846764694902669320) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3326251) (lf 122060555403356) (lf 1171471)) (node (lf 1433647) (lf 954870335466537012) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 108863664209928) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 8781343810401557757964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1144037459983581280) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 1071955127940530202) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 9445579720543152078862) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 783709907374686232) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 954849992890810398) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612375) (lf 14764925020) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 8707745992987516633114) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1026913083346157608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294601) (lf 9371954891426951331886) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 12616957960) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1712289) (lf 3391803) (lf 1712289) (lf 1712289)) (node (lf 1433769) (lf 1026927929907249210) (lf 1433769) (lf 1433769)) (node (lf 123159329751244) (lf 140749501890568) (lf 123159329751244) (lf 123159329751244)) (node (lf 1076488969238724782) (lf 8191237151226128269324) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635278484) (lf 3178861) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 136352529055856) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 11006828580) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515448) (lf 8781587005880947834894) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606218076303) (lf 1134990677303123992) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 1008901984512376878) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 1071978769118249054) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023726687) (lf 140747824168986) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 8191345268403510935620) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 116561320181844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 9298276011418640646208) (lf 1695939) (lf 1695939)) (node (lf 1007723) (lf 1071965570347876360) (lf 1007723) (lf 1007723))) (node (node (lf 46732801122323) (lf 3260741) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 1035935129564659776) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 806229005224329230) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007667) (lf 140746884644876) (lf 1007667) (lf 1007667))) (node (node (lf 8043492070650799079562) (lf 3506547) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 1008892088639291416) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928845) (lf 1112503470323793988) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114833147) (lf 7231970434992514236436) (lf 17114833147) (lf 17114833147))) (node (node (lf 1297089471455674392) (lf 116558702665812) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1581121) (lf 1135012669683630144) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 720654007852449800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881518900173848766) (lf 8117504229121800667168) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355901063) (lf 3211553) (lf 8191345269503022563398) (lf 13355901063)) (node (lf 163831125229602) (lf 878300895061114926) (lf 163831125229602) (lf 163831125229602)) (node (lf 13758931085) (lf 9372081032898448162936) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639781) (lf 1153042459476590600) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957683957892) (lf 3244369) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466967) (lf 1135023667417153620) (lf 466967) (lf 466967)) (node (lf 1098999269653250196) (lf 12013699092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 103914386137229) (lf 3383707) (lf 103914386137229) (lf 103914386137229)) (node (lf 1423205656064114740) (lf 810731503327019032) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 69825498701911) (lf 1112511167039520838) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 8781587009179482718228) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12953329817) (lf 139648446849150) (lf 12953329817) (lf 12953329817)) (node (lf 141300197728417) (lf 1144008873956327454) (lf 141300197728417) (lf 141300197728417)) (node (lf 64328745918533) (lf 9932275720) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889525345) (lf 107763145932836) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1335429) (lf 1157563659344150720) (lf 107764756545596) (lf 1335429)) (node (lf 99517413499043) (lf 94569275416616) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276495052932) (lf 1135009372222488634) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705543946405) (lf 999887084514967560) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1216014783430647814) (lf 3391797) (lf 129757271130206) (lf 1216014783430647814)) (node (lf 7449468943) (lf 1026927929504596020) (lf 7449468943) (lf 7449468943)) (node (lf 16040714439) (lf 135803645329416) (lf 16040714439) (lf 16040714439)) (node (lf 62129856700463) (lf 87970325725196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 18143619768329) (lf 3162463) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023575) (lf 125353654616164) (lf 2023575) (lf 2023575)) (node (lf 6376087635) (lf 936836688792412192) (lf 6376087635) (lf 6376087635)) (node (lf 16443547861) (lf 8191237152325639897102) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572614550798358) (lf 878307490654584856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905906333) (lf 1144001177240715294) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194702) (lf 15839158380) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 8117459189826991996954) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 8781541999571487998020) (lf 2483101701)) (node (lf 2751782947) (lf 1116999921246863400) (lf 2751782947) (lf 2751782947)) (node (lf 180325276237832) (lf 1135006070466281524) (lf 180325276237832) (lf 180325276237832)) (node (lf 16711983273) (lf 891820483057057800) (lf 16711983273) (lf 16711983273))) (node (node (lf 1812111379) (lf 3309885) (lf 1812111379) (lf 1812111379)) (node (lf 1581229) (lf 1116999922454822970) (lf 1581229) (lf 1581229)) (node (lf 6107586579) (lf 806234502648332300) (lf 6107586579) (lf 6107586579)) (node (lf 62129856946257) (lf 108861046964236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165808427158) (lf 3342701) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526425) (lf 139651063988336) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817045) (lf 1071946878650048548) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114361) (lf 130851414065166) (lf 16712114361) (lf 16712114361))) (node (node (lf 7010483411371519295630) (lf 92369446854696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 1008905283047260212) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450596896) (lf 720652908340805640) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358985967) (lf 90170691190816) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 8781713136357328388164) (lf 1006706695)) (node (lf 1333096278779019300) (lf 123158389948512) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794243) (lf 1135023662652325972) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 999913472794427400) (lf 16040943843) (lf 16040943843))) (node (node (lf 10182981059645284720658) (lf 3375433) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 103916265447589) (lf 1116999922857476160) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785989) (lf 936847138313863182) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 8781650055176219508748) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397525) (lf 3408249) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 1144000077460652056) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890863261) (lf 990899682174271556) (lf 123709890863261) (lf 123709890863261)) (node (lf 17114816747) (lf 107762072190996) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 123155772080195) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238779568160) (lf 1008923974744932438) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6913040483) (lf 891790796242665480) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 122056528871456) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740061028098481635332) (lf 3227941) (lf 8781650087062056714310) (lf 9740061028098481635332)) (node (lf 1342130966965370914) (lf 878307492130979886) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8707854109071898083468) (lf 98416222961672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1071986461069115400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910023) (lf 3375445) (lf 1677910023) (lf 1677910023)) (node (lf 516135) (lf 1035945575126450262) (lf 516135) (lf 516135)) (node (lf 12618104419007622332438) (lf 999897533499818004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 7674566188674247294990) (lf 8121131109) (lf 8121131109))) (node (node (lf 6936696433977169445004) (lf 3539327) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 9298023787849274884120) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 13960110160) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419804) (lf 130851816718356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1335331) (lf 94568604327966) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9371954882630858309662) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1071938082556772360) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926621089857) (lf 8781532974780047196196) (lf 70926621089857) (lf 70926621089857)))))) (node (node (node (node (node (lf 548869) (lf 141304359002305) (lf 114360215797796) (lf 548869)) (node (lf 15235063971) (lf 963857191004717086) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 9297969753449839362088) (lf 1614019) (lf 1614019)) (node (lf 130307497681061) (lf 936833390257324040) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 17985282052) (lf 3424553) (lf 140751448047696) (lf 17985282052)) (node (lf 15906349229) (lf 107214061568046) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 98417296834568) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930401964) (lf 8781289767206029213708) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1026943873429831776) (lf 1564857) (lf 1564857)) (node (lf 122609976533143) (lf 936833390257528858) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 7674584203072756809742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 85772108652568) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 1008889886931681304) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195735) (lf 999913478498795600) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768237) (lf 90170288537626) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597575) (lf 3318163) (lf 114361826410556) (lf 1597575)) (node (lf 125906229469349) (lf 837761898996252712) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 1117015864433901664) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911075) (lf 891802890870751240) (lf 16040911075) (lf 16040911075))) (node (node (lf 7600842271574514024582) (lf 3359031) (lf 140753461313646) (lf 7600842271574514024582)) (node (lf 16040583343) (lf 864793392365174842) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 120958292295688) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 90169349013516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 1135032463510175844) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 990879885126164512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974951) (lf 8117459183229922230286) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 1026904287253135384) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298010295745849426076) (lf 95669055619118) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051153) (lf 15972884590) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 8707800036183045177370) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3260687) (lf 8707800059272789360708) (lf 2483200005)) (node (lf 3154436103) (lf 107214464712756) (lf 3154436103) (lf 3154436103)) (node (lf 876635) (lf 1008911877164236864) (lf 876635) (lf 876635)) (node (lf 16644866216) (lf 1071964470836232200) (lf 16644866216) (lf 16644866216))) (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 954870336271843392) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 16577036300) (lf 14430134419) (lf 14430134419)) (node (lf 1657395039200723024) (lf 8191291194421656813580) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 50031738707987) (lf 3457393) (lf 50031738707987) (lf 50031738707987)) (node (lf 9150449853405299277976) (lf 1144052853146370172) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1567305453124927572) (lf 990895278289027123) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8389615707) (lf 9445795893325266255886) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140077751713934) (lf 95667981738030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 1026922980091658298) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490593) (lf 9395339272) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 8191237162221244547104) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2617368583) (lf 3244315) (lf 8707800060372300988486) (lf 2617368583)) (node (lf 1384615) (lf 13087637616) (lf 1384615) (lf 1384615)) (node (lf 8634058124478226382986) (lf 1144037459111051360) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792478821) (lf 14898937864) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 1008922877850550356) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 16577052686) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056439) (lf 8191020979543525720078) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 3187075) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 1008900884732313624) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 1071964471440556100) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 9445615752638705991700) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15100813471) (lf 10470121584) (lf 15100813471) (lf 15100813471)) (node (lf 11806492703664571351072) (lf 1144037461124431968) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 15504007331) (lf 1062927584632881160) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 9445723845626832846880) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286739) (lf 141304224751841) (lf 9445669804630327558180) (lf 286739)) (node (lf 55528894275619) (lf 1035935127282958366) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1008898683024703528) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1062934181702746120) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611119757) (lf 3195179) (lf 9445723872015111913552) (lf 11611119757)) (node (lf 130303739076749) (lf 1144009972192886830) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 107764152565768) (lf 6375989263) (lf 6375989263)) (node (lf 62129856929895) (lf 7674539165976971395084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642899) (lf 3490139) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1117015862219309152) (lf 1564851) (lf 1564851)) (node (lf 1108007568553853078) (lf 16577151002) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 7305757407988951777294) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 756688309610414104) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472885) (lf 94568604467230) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862863) (lf 1071971072536854608) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180221) (lf 7674728324857902694426) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3547567) (lf 130854501072956) (lf 1335443)) (node (lf 6641602578041397330052) (lf 963877533915988008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 139649520484464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1071946878649925640) (lf 15503777959) (lf 15503777959))) (node (node (lf 1319053) (lf 3506487) (lf 1319053) (lf 1319053)) (node (lf 1071961176664227982) (lf 1008908580441292858) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756686) (lf 130849266098184) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203773452463) (lf 7305793435686459179020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345582600) (lf 3391845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120705081) (lf 1135033563021803622) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 936847139790258212) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 114358739402766) (lf 2023655) (lf 2023655))) (node (node (lf 87421577519247) (lf 107212585173016) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 123156846313568) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 999920075568562268) (lf 53332689952801) (lf 53332689952801)) (node (lf 9335178535360133824700) (lf 122056126218266) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 129755526299716) (lf 11074117765)) (node (lf 15503515811) (lf 105564659540032) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 1116998268758130752) (lf 1794253) (lf 1794253)) (node (lf 893035) (lf 990900775847247880) (lf 893035) (lf 893035))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1008913531800387648) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 1071955127001006092) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 122055186694156) (lf 958515) (lf 958515))) (node (node (lf 1270064576834265106) (lf 3391859) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228341787) (lf 810733705034629144) (lf 4228341787) (lf 4228341787)) (node (lf 123709890978005) (lf 1071960072789655603) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 7674566191972782178324) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293663) (lf 107214867234874) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 1008911880117026880) (lf 17114325167) (lf 17114325167)) (node (lf 141302345375905) (lf 1071933684510195720) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106334) (lf 7674737335355692335136) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 129755660517446) (lf 10134610055)) (node (lf 1515689) (lf 138551552737404) (lf 1515689) (lf 1515689)) (node (lf 14027432077) (lf 1135043453861691504) (lf 14027432077) (lf 14027432077)) (node (lf 1639378441600868458) (lf 999920069864292360) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 116555749425219) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 891811142442729492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056371) (lf 7231817309306648477710) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638229) (lf 3416479) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 1135001674298916888) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976408625308) (lf 13289021510) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889558109) (lf 114359142055956) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12953329821) (lf 136352529350776) (lf 12953329821) (lf 12953329821)) (node (lf 12953559225) (lf 139648446742640) (lf 12953559225) (lf 12953559225)) (node (lf 59930162520133) (lf 846758097832804360) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590897) (lf 103365099356196) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1106053) (lf 1157564759124410560) (lf 130852890460196) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1134993976845107230) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026937276964839618) (lf 1026919682630516788) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 134706081079493) (lf 882793492458504200) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 43433863667727) (lf 3359023) (lf 129757136912476) (lf 43433863667727)) (node (lf 3154436111) (lf 1008905281906409524) (lf 3154436111) (lf 3154436111)) (node (lf 16040730831) (lf 108859637678088) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897071) (lf 7231844329804901122060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1144037459110920259) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 1112519960179884058) (lf 6241869907) (lf 6241869907)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696870927) (lf 837753102903230488) (lf 34636696870927) (lf 34636696870927)) (node (lf 103915996946589) (lf 963857192145567774) (lf 103915996946589) (lf 103915996946589)) (node (lf 122610245099679) (lf 14899634270) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 8781532969282489057306) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3178765) (lf 8117459212916736180292) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1026927928699289640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399625) (lf 837768494254080052) (lf 5436399625) (lf 5436399625)) (node (lf 16711999717) (lf 990895278289027080) (lf 16711999717) (lf 16711999717))) (node (node (lf 114359947870348) (lf 3440955) (lf 114359947870348) (lf 114359947870348)) (node (lf 1581231) (lf 102263910432826) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 806222408020246540) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 8707745985290935238668) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 87971199107220) (lf 3195245) (lf 87971199107220) (lf 87971199107220)) (node (lf 12416622761) (lf 138547794247792) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 990890335318802468) (lf 14698569883) (lf 14698569883)) (node (lf 1693419988264583224) (lf 120955809267726) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122608365592731) (lf 1135014318682636312) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 1135002774078980142) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 1071986465699643500) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8781650062872800903194) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221798021) (lf 3227927) (lf 8707854102468317904964) (lf 13221798021)) (node (lf 1384489) (lf 117659288035414) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 9372062987713613070400) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 1153030364848504840) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 105562445316160) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879364) (lf 882803942785318926) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 8191345237617185357836) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 3539315) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528627387) (lf 1026906487148806168) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218709) (lf 13154803780) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 103364025614356) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297089473536073758) (lf 116561320050772) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 35738222010401) (lf 1144019868938387520) (lf 35738222010401) (lf 35738222010401)) (node (lf 9445746397716005126304) (lf 738668406630367240) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3277089) (lf 8707854103567829532742) (lf 13356032135)) (node (lf 163834346455074) (lf 837765197531136046) (lf 163834346455074) (lf 163834346455074)) (node (lf 15906611405) (lf 12013461512) (lf 15906611405) (lf 15906611405)) (node (lf 130307900350637) (lf 1062971565098647560) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822230220957885309060) (lf 3260753) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 1144030866671910996) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 9933086740) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 8707556835206096961550) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572181645) (lf 3441023) (lf 121506572181645) (lf 121506572181645)) (node (lf 1423205656265465908) (lf 8264979098121896673304) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 53332690001951) (lf 1062958375723958342) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 120956211920916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813465) (lf 139651064234110) (lf 15100813465) (lf 15100813465)) (node (lf 17248559289) (lf 8265006123018195828766) (lf 17248559289) (lf 17248559289)) (node (lf 64328745918501) (lf 990873288056143880) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889525313) (lf 8117450188125295378468) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 8117450201319434911804) (lf 1597573)) (node (lf 125905692565667) (lf 107213927809064) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1008911881190768704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1062937480237678600) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1216014783430770703) (lf 3424565) (lf 130856782774366) (lf 1216014783430770703)) (node (lf 11142328850567594819598) (lf 107214464221236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 417800) (lf 13893165199) (lf 13893165199)) (node (lf 69826438324271) (lf 8191075021639542636556) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619751945) (lf 3211615) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361316282518) (lf 125357412712548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 10737836064) (lf 8255168603) (lf 8255168603)) (node (lf 16443547829) (lf 8707745986390446866446) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572064459407374) (lf 954846693215076376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7084401006900703232156) (lf 94569275555880) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8265145767599913156766) (lf 15838666860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 8191246166121964421146) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 9445624786226239815748) (lf 4630585349)) (node (lf 3154452519) (lf 1134999474403246120) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 954865383100809274) (lf 745551) (lf 745551)) (node (lf 16644882660) (lf 936856480001851400) (lf 16644882660) (lf 16644882660))) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 1581225) (lf 1135009370007896122) (lf 1581225) (lf 1581225)) (node (lf 14430150867) (lf 891811141905858572) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 8117459182130410602508) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101165808427156) (lf 3285391) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711688377) (lf 1135043454868357240) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 882808893070671932) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 140747018862606) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191075032088930599054) (lf 107213659275304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 1026919681556774964) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212113) (lf 738667307118723080) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985951) (lf 103364830920736) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1543577607) (lf 3473689) (lf 9445804930211334963268) (lf 1543577607)) (node (lf 10920724715757726105608) (lf 125355869429860) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925315) (lf 1008923971792142422) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 1062963868517138440) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981059645083369476) (lf 3424585) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 1135012668542779456) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 936826795805245454) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056437) (lf 7231790287708884205582) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638235) (lf 3424633) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 711652311524687896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 999906881429028932) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 8117450179329202356244) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805829785) (lf 123158389817440) (lf 10805829785) (lf 10805829785)) (node (lf 11806492703664705601592) (lf 117658214072406) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106993846205060452603936802) (lf 936826793187459080) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841377) (lf 129753110380576) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1155211) (lf 3309861) (lf 120960238452816) (lf 1155211)) (node (lf 12684992677) (lf 954870335063883822) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 98416625664008) (lf 5436465223) (lf 5436465223)) (node (lf 130307497500845) (lf 7231763265011608305676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838675991) (lf 3391829) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 117660831318102) (lf 516119) (lf 516119)) (node (lf 12618104422856248573974) (lf 1071955127537877012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131093) (lf 87970459942926) (lf 8121131093) (lf 8121131093))) (node (node (lf 8117288054694580748428) (lf 10470121539) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399665325) (lf 8265096191712208519192) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 13959618640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 140747421515796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 303139) (lf 783713205909569566) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1144001175227334686) (lf 565315) (lf 565315)) (node (lf 15906676963) (lf 738675003700232200) (lf 15906676963) (lf 15906676963)) (node (lf 70926620958785) (lf 9445615761434799013924) (lf 70926620958785) (lf 70926620958785)))))))
set_option maxRecDepth 524288 in
private def p38169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de27280eea3eb43fc49a51f3887e461a8d9c407236547c6265854aa3df132c07948bb927e22ea420c8bf108147b63de86b690ef24fc43b51eb92d2244a286c7310a1947a649c91e7a1f215228f2c5290b41478629487c323c1478e29491e18b8216828efc40708ea014430a841aa3bb020c06387b0a3af00e48eb51db818e14d40aa51d9807202228ebc441237d4756398872d0b45474e398872d0b3947461a6902ea39f114422591cd8c561ad28e5c0ab1fb5472639e86f6a30b46c405e918490d324fc43451c78f8616823cbc78b0f2e1bda8dfd1bf011147163bd866f2192022a8e1d1ab1231470616982d1006946fe864866e9277248c49d866ea37b42542da8fdca37700240a551b98c5610b28dbc43320e546d6014801b08f6024a8d9c05508e2139420c51b18082021a311c2430c4546be02091ad811a432433651ab924624ea8d4c4750125469e02b841c86830d0409e512f821e142a3e9c72d079644ba1aec72d0fa50bae1c3875b0f510876167837f05da0bac1ae8053043a031c01a51a58e8a1c943ee869b0f6d468e16680e506720bb28d0c08322ef0b3c8bb515b82e605bc277511b957e1fcc55d4ae3a236456c56f87db15c5456e3f387f3168d2b6e8ad8adb167e1fdc599519f847e449a8cec2972215466e0ff90c6a333170c2b548ef91de11228cbc841117e23ea8bbc3c906b91d063958740906b256441a515d88c6116c2d091770b3925ce8ae8972a32b21148c9c969126d43a639590e8a32344cc16d5179868a43a28bbc08301020f0c08981bca29f453c56591771345453e8a791791331453e0e8914ea31f00b401580190042116c086810696771f6c3f78b3a96872d0c3ee8b3286a70b1c1a9518d8106020418583070379286e1d683b31402229450d518b92ea25ca8c4c5210332052a8c3c0bd029527660f381f1137123464b488d0838f071c4ec51858296460e8678836a303044c8bfc4bf0a1945f642088bf11b125c648e896711e1232e46588cd12e1227e4b0889ea2f7035c16d48b392ea22ca8bcc1cf131945de0e581d1141145d61d683af14ed45c68b88a70a2e7020c1c19112a2e329343f38a68a2df27b43f189f4913b0c5c09a482b9056227416d516d8bfe1bda8b5c103097213f28b4c1c305b52c3e5998b430fd22c3a8a2c723065245128b3c6ed0f5544861e786b4961344845848b330ffe2b5a890d12122ce1fec56551678ffa1ffc5844b15962a1fec3f28b3a920b45744825165847e29ea8abc7ef14c522961e59156905f20bc45242db858a0b6a8b1c72d0eaa1f3a47fc96f11fd45864e887fd13cd44a62af81f32251457e166838f066a1c6c1765129810601fc894515d92ea256a8add15b0fe61fbc56b515b966e1ff456f512ba25604a250bc1c90396456450b514b86661c8c8a54889929222228acc0830102164c0df515781060b3c3b08364a2ab27c43f789e6940f03fc07d8a06a2a723144afc96112bd454638b87aa962b2c243f18b14a29f073450142f1859a0bc24a6c083059e25328a6c7550f51452e1308737229322244a48962a28f0b3419a82eca28b1cdc16c81c3a26225720dfc1bf062e070a8a1c1d5228320e489fc96910e9071e1e881c6a27b1c6c3d5513b8e361d543d55139905e232a42ec96110b925361df835c838f020c0408113038d24ce4a48932906320c44a686daa26f445c42c513588c6114c0b98566a267230c898c96f113944be3b087d2914f20c44538302a25b2314443c961110d438618190e110b144ae42e89611189251e4a48946a2530e540c051278662098409688891292217a892c71f05dd448e46083dca1ef1d5487b87a6a2432b6c4008b0e90c308bc30f482d905a21820e3c59b038d447e167872d0ec21bda88ec2cd05d50bbe16682eea2372cfc5a187e115b54466327866ea22f25d44824255840a0952429c93f10a5445625f84f08f6314bc0aa42e9859a0ba23d6c7b10dbe1eb2889c2cf0eb60d8a602c32f06523012888c731021a12fc285510f859e0d72886c7190f5d442e1d783e506064384460413f8dbe1bb42774137827e0c2c09b5109989a319c3fe8c6a98df313c63787e118e1441e09e81ad063d441619e81e102790fb61fb83ed063d234e4ac88d289ff1ca427f50bb80a242ea27ac29f0606226c4b088aa885b102421644ed89da1b8c27a51038dbe1bb42755101821a04f2083c109020e167c2318034a1ff259c44650fd866a0fea87dc83d21f324fc48b50f7850e1eaa449c29d0139209e4138892a1eb195c233487f924621fa879c5310ded43c68658276911f25a444750ef813a432e865888ea1db14d423350c78086431c04450eb8ef619c2874c70f0e81439e2a08670a1cb25bc4a748db92ce236a871c64f0cd943864ba88a6a1bf10d483950dd80660094315842ca1b7047c0ea50d9911a259c41b50d780d20272860c3d10eaa430286ac09d21a7110413b50d1906e210e4b38842a19f259c43150cd90ca432e4b48844a19324ec491883ea18f085c43ec83b12b221f2862c5430e0a1e02494c92b1251430e25c84faa1831cb42c988050fa542fe25086b886c30f2c3b08360a17b129405350bb88ea106a85cc3b1039e0f9285bc33d03ea04f285ac72d0d5e42ce1298634a163043428550af84de099c18f50ad86460da41ef46238bba188a399c7230e65) (ReplayFast.packedGroup 6 0x4b6e1e38922a5b3195c1418684a5af066404d52d589a6036a969c7930ded4b4623b92cf8f321a024b0c83f106e209c4218960a59b002c04e52cb908a20e404552c9903e4b0a963c4c50b2a142a962c7690d014b0e41b808ca583015c30d841ea57f207440d87550fad4af61e587610fad45b6305916ca1a7434c85652bb89220a7485652b98896116434252b7a1b209da95ac4bf0a154ace4348448a56317b434252af8cae1a12956c51b029d4aae28a854691b32364954c841010d4a9e3078684a4cf07f493352a58e321eaa951c4cb01b54a86239860d0d094a7e2fc81ff0ce247d413b528792a21f0c943529d8f86167294dc84301354a66434884701354a5e3b48670a52b43c405046678cce152a949c1ff04ed4a463158428a51f034c10950ed894243b2946c46112a120a632781ff105223ba945c27725132254477528788c21ac2861c20721854a160ae916aa507498420d52818dda143293fc637103949f614e8276a4f720dc04552798c4213dc21252778a2a23ba93ac49f00e60a540535273840a00d2938c51b029949be27086f6a4d7111c2a452038c12187437b51fd8a6a25428f6c4d30825471e867851b238e052a8f0c83312ed4736867851b029e471e00888a8a373146c90a516b818e05528a2c47100aa139420f5107893a4732099c05d013504c60988133063d430e30186270bd5083e107881ea15b017404e4b43893e01cc0534b3b8b4225d63b083cb06bd25be0cc918912db002404d49698b8614a425085a092cf01cc4734961813a002c13b410b8212441a083c10b020d2566380914492af1f643a049558cbe47b24a9c4a12401254625091c6929f1284901494996762d0a497c72922d5188e39386228c4b1c9c312441387fe104a280c7290a0113ee39484fa925b1ca486147398e461ce239ac7230e691cde391873689fb1ca427e47b98e4a1ee23ddc7250f751ede39287b6884b100421242d9858a0b62495c3ad2159248e16791fc91cf12748dc48cd89424782445c8cd111522fe4b088e690672584419406d92c201b2414c8bf1051225645f8894910322fc440486d917e21b242ac8bf10a9212e45f884a915b25a4456401592d2005243dc96910f5149e4958526921724ac485490192562402471c92b11c523864a488e0923b25bc4a7490f92de25b2476c96f125d22d64b788b4912f25d444b45df9246177a45ec923117904164ac81049047256441148a992ce22a240fc967103d23ae4b3891c8db7255c36d48e992aa1b6a473c9510db523964a986da8bbf24b42ef4527921e149a224c8eb089122be4748448915b239c22448ab91da1122454c8e508910c0e457830290af22b4181483391560c0a410c8a90605041642b810480db20cc036401590420052414c8290029209641280149047208c00a481f903e005286bc48b21ad45e63959178a35301fc8d451a587764692897c4c7225d469e20391a68f63020c3d84c05866630120abc08302ad054e041815282b3020c0ac415b8106056a218c409086110a62048428a17b020485e40a78102029a3e7c72d0f9d0d96167836486c70b3c1b147d78e5a1f5a3e8c72d0fa1055604181548993102c264409380fe024a20cc40708311f5639687d4819f0b4c06742ed859a0bb2859c72f216518d63978634885f1024217442b881210aa2f5c40d0bd5105e2038416883f101c20f441d880e1072104c2d10411437624e90dca1631cc485845098e621422288c7310a21142e398850a8a1f1cc428750bb880e49aa50dc3b1143524fe20390ba924324fc490526d8c521bda935c05708e2138c30e841ea4d3127423352498a5a4922933c5ed0465499622584570acd498e15082549283248c4a052618c02184437b525f88e2106e203841aa4bb193c8d7420d841a036292dc053046549663108642a4af192c3545255894214a42e1859ea4a723cc928c839010d493e38b87a8a49b1dec2a450e586061b6c87288a8847309b418f423184720074118524b835e0c7a924c52b0ded491e90486b0a48b470c33851ff904e21aa458c303119a22c289fc81923fe206a432c96910c9244e89f8912a487191c32285e10c69490639d881ca47f101c2348418907325a441c4d4b9a92352c18f523d8816119a8edc40700ae106a811d01f0ee2408a48bc08323b50d86167836091ab245c49f88d4a47714a42b352398ebe0d72908c77b0cdd2236908888ca3d3110421f877b23d148de3ba9096a46b16dc2a452338dee4824206846690c7218c06d8967109948c639f881aa45f053c007827aa45b12fc37b522b822e0362914c73f063d47a68f4866ea44f1cfc40b494f929e1b6a912c04d02c6031c07a5223804a08ca910c547243f47ac4794937926e25a4479518188e24602427c969109d487623484b4a303101c8c08564a437138c26e9208a20b04248825219907a21dc0ec518189c6137490549278e62460246fc92712c2237a90bc0df10a325644285215817a053a909c8632423259c467490992c224221afc2cf06bd483e08f91f303a64836431896710e54666294919890f322fc43c520ba412119a8bfc73122fd482632f865d0ded481e16f831ea40b00c423351c78b8e471a901c7cd0b4148063e186b6a3ff1c3c3d751fd8eb60d7a604c40d0ded301e6048369180d47ee1b9888d12ce22e28fcc5a90a91)) (q (ReplayFast.packedGroup 6 0xdbc609548da916418421c9034a91710d421b9040a913413c83784351cd1521e0b884e500aa03d2a42c4850139520e0b983f50f3a0e8a4b7d0cf1086123c4b754818bfe4922a3fc869107a0232a3ec05d01312fa611f910a978f121404f4bbf97d22efc1b68bc696d32dbc5b5866916d14e9638093a4a8f7257c4a2547988c2115ca3bc72f0e5a1ac2a3ac075085951ce02980eca60f4c1c8c4d0cd2311031602980f101de0b340625471892e12d2a37c64b090622a294dc05d253620daa36c961011551ae0c3859ea8d325b40a554678a36052aa32d1b128c743ec2a354618a3615222b7c515090222b22b4c569089e15baa2fc5a503a9514e41c884328a6021a8f3d1e7089151763da8582a8b705843d854598a6a069c2cf51878a36461aa2bc86d123551568cb84aea8a7000404d54518c9e09eaa27c045010d199e1ff804509a6021c41b883b107a22a446990f90cce104aa26c11f017a036c4268843219e4e12a25c017004614bc0b581590f62024c2b583c9070e248aa24c7d50f9e0c1c345c6df0e811a0e34184510d15511e21984351cb1511629a8156849b00d48e0824d063d510e37f873512ca44e485c512da25a0f92a20c0fb039a04b23acc7570eb2119aa1fc345027950f60ef80a3038950ee1dd87b6a87314544555437880e11c423354358eaa20143d354338e0a0cb41b7917aa8633f143b88fc8a3470e6c8d1542f81ae04a2a16c3b128571fcc197873522a60f82a14c6570d0d509e3aa835ca84b005c216542388da12d28fcc51523f14f160cc8521278a026aa10c5290942119a9efc05727bd507e0218088a83b129435a50bf8f8642faa0dc281012550663da8c66a82f43449d1539b8c921da434348a191122282442d39b22d517f612e88850bf950569908154a8271184342541182c223b62978566910b23b4442540f88c2159aa06c5c12539502e0268177012549be274926ea80b0144144860d2809502629a940782c645aaa02c093083e158c3455403869250062978158a7ff146c9db53fd815e3efa94ec4a125394fee28d8546a7f3112487c8544a7ef05740d3916aa5bb183c96e53f58e56190297fc68b0d0a1d5c97f53f38c1a4512964c1ff25914fc6411883aa7df183495753ed8cb6196427184dd0ded4fae86892baa7d307fc00a53e78cae4a829f2c0ab1e214f8e42588fa927b062404d4881910224f29f0c7990ac94f7e30d925ea7bb248c0ad53db83fe085a9ecc4a30b3d43268648088a7af146c45653d58b8215aa9e9c48f0326027a9d7c409275d4f46317831ea79f126c21653cd90864ed29e5c53503894f2632b86b6a78f15b43ab8660a78b212c4774917836a245a052c457014a45aa9d9c71f27650316062831ea7874acc0a753c186be1d8c23353bf822e03ca27ac5ed127d0ed61da84f4a77b178437b53bb8a6614c430253b9849a0822025c04b0bf2104a9dbc64f11514ed6034848b01354ece114911ca763193c45653af893a482a9d6c64f04ed4eae0ac931f02a94ea60078276a74f1dc42db854ca74b0ca439a53a3853a435a9d0c7b516b94e7e2b585670e321d5c37b539d817a4d7a1e5c76107961f429cdc3c902b14e66487877ea72f12fc2775395827e198294ac29d25294e4e0c985ab267d4e4629c85370c0b181430b86f6a71f47ac955538da1f211229c5d2ab26624e26425891aa70f49f486590d6a70b017499b5383831204ca9c0c6150469093e12785e704114dfe0c3916aa6fb044c287537b907246c29bcc48d1151215642a891aa6ef0f1c1af537588222b4a9b9c4df26014dc6053936f837206ec18f536d898e1432955c5ab25554dae0b39369818e05629b3c46702b21d8c1af53658a521592064c0c926c7140c26453618172003c07a82d5043108861108034a6bf062c290814a841b083440f535d8ca609da9adc06f00e20c7a96cc47325b1492e0d9924aa64b031c992916aa6b3148c29284d926af24044745355a602119a992c15903664c929a9c9750b454d4628d81890296483690681d4a69f146c0c4929902954d360128234a697229c4418260a693193c13d90d901154d1e3e185daa68b22c44865343a196027a98ac40926294d060c3809aa67f4cc499ec1d5267721dc423533980ee0c7a998c48f26614cde0c49335a3e6026a999c0bd01b54cc60c9809aa65f01a42458189265b494404d532b8172056a994c4770f3e139c2b653278cae43b604190eca64b248c2b6532383120262990c56d02b24c7e1e48922a5b3186c96c531d8ada4a5e2f69296a637183449f53198c56190a98bc47b051e013c04953158cae49a2989d17d23d94c46043885390a620f2987c85110cd4c363cc90e8841f083c06f530b8e2a4b9a984c19923094c1e2478199013d4c16076872101dd4c0e2e6856aa4a3494442253018cb64bfe32c86f6a5fb03b4077872122394bee38f82f0a5f302f48c452f78ed2151293ec65303fe49f297ac84111dd4bce92486f70cb6119a971c081094a195c30792e2a5e322b448f52ef880e11cc233525b88e6496a976c657220d4b5e24792d6a5d34ba437b52eb840e4ba631485eaa5cf0cec3a052e5805e08ca92dc61b23b503de92d82ec81e303dc00d80f0a5c7430c96f52e18a6e1bda96fc4770d0248f63cf878d249248f437b41a383464a1296ec28304d6014c119802f01dd) (q (ReplayFast.packedGroup 6 0x2aac08380e501d2118c229808103ee159c4ed897f231e54d479b497f8ede2aac08380e503be26e44e081f713b60acc4e3846301d2114c2b3897f26b2025c28d9535011645cc41b89cd04e622a2555c76f020e03a4229808300323e847048439155550b67df82e11f794d6683f8e6508a6006421c841920954c4649b866ea3471dbc0e4807f010202da89ad18b1105343e4e384650106116c0408ef5053a1adc7d9476f86721dbc084813d03be1dbe3b780b51a1e44d408380e50672020467989b9027216fc2e28f371e7e463c4f887751e220b943a089ed0fe6468a8c7c10701ca02048b989cd069a07b4788476f816a343c89a810701ca0ce404089b9027216fc2e28fdb1fc6463c4f887750ede3efc172874113da50b48d1c9c1071627428c7c10701ca463a89ac10701ca03a423184530ace44d47ed89db2a6a463e8b989cd069a07b47df513588c6114c2b3845b010233cc4ed89b91e6e073c2db95350272274489a8f3e9a1f02d408380e501d2118c229808308b63e0468785671f5a276c4dc85ab039e16dca9a8faf13a23ed489ac8070b41343e04080831dea02d47c0810701ca343c7c589b91382064c7d785c51f6a0af41ec89d09a1f020c03f8e91020e039407482d508a600641708f8703fe010c4ea8087107e106443f8f9108220862083c137016a041a679c189137104e609c8eff03163ce209cc19903123f72083c339010601fc0838e91027233cc1768eab0dbe0d341b181e9139933ce1b381390392041c16a81172a720ce41f88cf31a1e0dfc13f839705de1c5438f95369a1f33cc0f4807f01063a44231845b074a077c0fb88a51372168467bc1991d9d33ce38d91a303db0e644e0413980fe020c0838e9105aa045ca9c833902723a740848189137205f41cb89fc820f0b5408b95390672119423184530106116c0838f4b1f4201042428087106e20ec41e88391086214443b88f301b20384004809b013a061c14e8fb303da04e47c0810d26623ebc8c785a30b4a1f0c0ec84af0bb63ed41ec86c11f163ec414386f98f4a1a1a0f6c4cb0106343c7a58339059a118c22986f905da0ba437186df0e36523c7c884d31f5a15b40f685648df3132c0418f4b08a6006437c8fad09a62aae20c8f908df307dc89a410785aa045c988810723b237d2083c2d5022e54e49888f6f090a0ce441b8843020e1be400780090136050c9a4953d1ef5041e41b896f1ef220f443b8117005a00ac00c845b02723d4408681070312517a37cc2d5022e54e4988883712de3de44208f6f090a0ce4229953f1ef6193ca9d86f907320e5c4bf919911de146c7bb46f9a19e33dc679808305da3d5c37c86df0e420d34a6f836315564d240a7820326b154fe19c953daa760a0c14382e8aa7707a44e05539810601fc0408ee51d063bd4988c041017a4c4406c553793da278437e89d113e227341d6942aaa6b27542a189f0915f234c4575533900643a2a98c7c7035a1682a89d5130b0124964258924aa5f05ec145552d82d6024aa95c2650c5e09523d1c7a30ded018606080fb0295017e02f8060aa530b74136822ea933123ca4c428b809e0a2aa93c6f724121034a1055258b6a12baa91c1b3018e4d9a145c28b012554861ea83a8aa3f2084385882aaa3b082401a551b869a194c8e65519a43e1522a8bc065031a026aa8ac18707aa075a911c01724451aa642489410d51544e492884b0135544693e90d92361543e28d81890299543627b86a50c4210a2a85c44300221114a83834d10d721aca84c82704f5541e1a6814eaa0b0dc43fc8374a37706240eb887510e62194421809f013210fc8dd5503819606840aa5501866e0ba2a7fc2e1045d53f60b28916a9f743ec04546198c32181c37b54f9a8aa46c2a7bc5a729eb120425754f38906120482d5413889e504aa78c77b0c9646faa77c191026553b624186bd095d4816041853906b24812a75c4b50b164a42a74c46923b5539e32b8477284248e423354e592ee1ee2a71c60f08f60a3c95754e18c9e0d3422488ab10d2209c0a7800f28a1537e327834d239953762d594db8a2a4932a6cc9370cd9535e234841691ab1da4335454591aa1512a6ac8d7235619aaa69c1130a1553463078682a99f1524a66d2a91235532e29a85030993033426454c988da531e2e284b4a98b518c04654c38e3213baa60d0af063e52fe1f782c0a8831e6c34153e18a5217049f0542fa8c6022a1dac3b504f50bd6193942e825f0cc403d94408207040c4964127825e0bd4093533980ea4ce2a5ec475083123b60b588eca97725bc41b54b9836a056aa5bc529093616725e2cbc5179e0da45de54b580a2107a030c061114d52ce1a68fb0a963452439b54af81663b42a56d08329572f448275269881249a2a54c2d7169d529e039849f08554a4624e929097a310e47344bcd979a10445e8433d867a0feaa52c10d0a19528e18b83070279528621584b109361762a4fc21106ed48169028158a69b005c9a6489d867a22741fd549d830e42f2a4dc02f046952660cc8132a92f11c420b5495a05a17e480e54938b260f443ea549188f205ec04953cf8a1a4f3c285548fa406520e02b841e975b2eac5d483691759490605e804128fe053a610c2cf059a520a60ec4332105306e3ca9240982b30546108c1906d2307260ad48f18360db460a548f86d6) (ReplayFast.packedGroup 6 0x210c41f882708a6020c7c58e0906d64aeca288fb328523ec20b8c0e5132203ec19681c9130220ec08d82d5010629b48b98a49058e05c46868e0906020a5c419910b10e202d40ce85ad1f410c0641b8843107e209c8694171858e03ec09181431a86208c02e8a1080c30af40b882871366088c4de80e502361c240b8830113a2261c16a806105063fba030c32d011a20dc867883f104e0d3409189cd04f609d445291a1088e27d4679814f00c21c943f082cb17d126ce0b88709011a20fc41382d5072e26cc18082831fde452c1a6812304f61da456d86532032405c3e18816942304b403390e08603020c18049b3906e046c04182830e6f3e1c4b7901286030a0c7c34171811a20fc413811b08ca01fc22d87370526088c11482bd05660c0435b81710eaa1c6c3d488030c8d0b9e1a68f808483020c04081db037d05c622d84650236023441f88270e12090418086b7147e03942318453010601fc1738171039205f4075856522b2265c87289b31422356456f49b3934e26ac33489b2942307248ac8a17039628443348a0a932f2a9c4cb81cb140105c6384808d1076214441f882702360b540b88a8b157e09d45538ab7144e0a5c14d87f7225905c6231845301063e040f881710aca1c84176833b15b620747da4a8b88c6114c1a68fbf03e205c42b28f57099602f406f430181060c0487293ad053a40bc1a68fb286035144180827a947f119422d8349114a514413d86b70603194c85142e782360394041807f0302060c0e481f101a20b7c173894d06020d24452945110324292180c301147e2b7c5459175052e44b2180d1a31ab20cac8ba83e5225a2314180823f10ba04a44ca4d5995a22a9c6ac8ad6a25b0cac896825ca347289c51c8a351ab319a4872494d8fb21d0456d494b86760bb2120c11b01ca261c4e889bd13c2271c4f3832d047e09744458887129623146ac824081fb03f44a6424193e245cc4e682c70e3626f44f089c7075e03944c3832d011a20dc08d82d52346048c6a183df04821f6497351a38e36343c323833b10061d02872c083296640b26acc7f70cd20a7436147378e12023441b811b03da0e2c1cb89d10e6e27c23ddc83f104e4eb239bc4650106116c13f82b31f0e271c4f3896f053a1fdc809901724024062384c08d107e209c43f883702360b54232808308b6086438481ed0e6e0e2c1cb89d113e21eec93e82871f62428c159896f0d6e279c84e87f70f8642923ddc66913cd1cde046883f104e046c93e82d5011a20fc43f821304321c244e081ed14da03944c8838d149a22ec1d6874906ce046c39b8a6905aa023441f887f0426086438489c103da29b407289910662468c1c68a4d11760eb44c083670bda082c41b90cf1086209c41d811b08a6006419d874105de1f6406880eb083e1eec46183de8f771d241638703116a243c1a9877f0bf24eb42f88d59052e0d4239bc703066220dc39b942b21ca256c0e4818903a225bc8c589fd14b21eec8ac8a70a3470e3452688bb075a1d243818367010601fc38a82e514d21cdca1587f312ba0724487918f82fe14ec3c04709811a20fc43f82d5043217b408d846508a6020c00c8709138243948c791a30dbe1c8438d8363083e1a24524834d2929468e2f6820b08a6020c00c911d05e20c1c075910f083e29241a69495255e40ba8c7c11b011a458641f882724f9439641f882724fa43928a5c33b0e2a4472872c0831f6617b42298019255e3ec42fc841b1f211c26046883f10fe0b5410c85ed0426095c105846508a601fc14986810e36447419d864686a30d4402e806521c204aa1a8c823129a030c8724241a19e210c4c389c713da08fc37e87372296256c02e894d114d046e16a846508a6020c0408ef502363c240ff804304823c441a68123011a1da441f887f104e0864a2885ed0d023cea120c08102363c2402181ff01ca0b5404681ed107e20dc41d887f219e084c10c82411dca0d440758987010201ec6f043518bda03942328453003200a404080ef083e0e5c78d86890bf23cea120c5ed10a202040ff8ce501063bd467082d508a6006405e80df01b2132c384833122c2107c1a783511e360ffc26785f31046247407e8241104107b61cd81eca2c302040418ef508c6114c8dc8f3711762704555c3990ad922ee1cb83811491048e1a6808d06ea22ec41e411b8102378401c80831dea039416a811b1dca0b84788834d011a20fc41b8827117a433c1b883750ed2048c05a8eff07b23cfc5558f3b28a21dec0078f37029217240e581cf13452aae232845305061a1a091c08105c23c4403f80b702463cec1418aaa82471da4231845301021dec3b98f371e7e05c4981411b8102378401c8ce501063bd467080bd011a20fc41d8827117a214406c811f0236048c77f80b522c209fc1418f111e760d34327945106e20dd413c82010ee6442a8b0c0811e5e3784015801904d608cc30a84391e352aae2328453254d25fe8b089ec929b03ec030876f887e026a111c46508a601fc19b82230526447438f871b0d010de69f591d883bf1c840759146820f0de44a640e592fe0392074c79b0d0d03968d1807f1d3a020c74880811d061dbc761810701ca03a419c846308a6116c4ea81df03ea07dc4dc89d10ace276c0cc8ecd0b663b3ca9a85a12a6627b4197944292ff1dbc03f8081016e)))) (q (q (ReplayFast.packedGroup 6 0x6041a783350a0227f426c8fb51f021704292c1931f5d14060418081037e0f0c2e083fa89b304e40c485c11fc50d3e04180fd00fe06042328453025a1a1c072834f0b8209040418081132227f4526813903963e021a7c2ff010640c47da90a50b7a0d340029348825b020c03f812c85ff03f4041807f0fb24c2c17f852515b625fc096c39b02590bfe3ec930b066a0bfc1c6838f22aa27b217fc7d907f60f144a482ff069e44a459f8b370fc62d1a1a7d16f13cd0bfe58a8b0e847b0af43ec930b010601fc2928adb073225fc096c55f030103f617f89c1069e0bfc04181ef02de03f47048df5008216f207ec34f02de07bc0f882ff025a03f408d8083007201743688f4b236220ec41a807d047a27f452c8a4d09b21402368c0390b790d3e17f89c105fe04b40f881ef069d16f6072899105ca29321a7ca4d14b227f407289910236118c041845b143613641a785011c1206641a68e67149222942d04501865a03ec041803902e20b9416482011a1a229c46090b8869f020c71a85011f150bfe09680fd0392039417f8223137a263c4fc81f103de03ec1a7450180720b921a7c2230566288408d829701ca263c514832d1462114c22d8a39096a14942568d7b1afe442a17fc0fd072e0aec4de41e5866e1c7c11382ee825f0104172412d81fa076c4de82bb03b6270207ec0e5016a03f40ed81e7130e276c03d8e59095a279a07ec0fd1382079419583d501ca02d417f80fd0392046c0f8852507ca2314464892910ba04bc4d18a0900f603ec096412f825e020c4d5898d095a3e840cc85bc825f217409789fc83cb02d407281e5069e27444cc81f100f62b2c72c84ad15ad0d3e0e481ef056e261c4dc89c701f601ec8cf42ff869e079417f81ef056e26e41dc89c685ff0d3c17f82fd0392266403d9126869f286c1d683b303b627d445289cc847b27040f781db1436293207ec23d01fa0af4159834f14360ebc0ed89c6869f079450183b914f508f63ec82bd0a4a07c44e889e70ffa4c2c4f640fd85660af40e480e50a020d3c11e823f02e2265401c80fc869f0d3c8964501857a03944cc81c9057a0acc03d80fd8662046c0418e09011620dc07e812d224e140411e80430e1114963ec930b1611140642f882d1112232412e83e522c913fe8cb808a87bb002c000817083cb076c0f289d0869f010c0ff870885cb05c410082d5023605c404688371086433c005800f033a065c27f83dd065a03f40c4818712de0b24231834f05ca1b5c24885251066231428045259b321b446d642e585aa046c0b8808d106e210c867800b001e06740cb84ff07ba0d241ea81890fb20b940ff834d1a6a350c11482dd05c607b41cb87412a6d0b960b882c90236023441b8843219e002c007819d031203f40cb82d509fe0f7419682e487bb0cb4046883701fa210c867800b001e06740cb8189030e25bc164883b10a220fc45e814f087e146c2928523013a091436b86d91066229c41088c510b204a406f82c9040624741ee870502451b66231845b1b32348c6ca81ff0b8634d42d0827f114a350ca828aae8daf0274231910b1b32348c6d6829d0da325446d344ff82e2023441b811b12de433c0078201065a03f416484ff1492053c45291730a4a29c453687250fc220cca7244ff93820cb408d808d106e03f442190cf02e2002c007819d031225bc164834f03e2296426c84ff0a030d341f044ff8016232449485bd04e2521226cc7d90ff21ffc5368a690e364b9a1a7c32d1a460b9641988c5069a0f720cec76f029505c6046883b10a220dc8678843107e209c08d80e505aa020c040870900c226444c089c102e20d9c0f6838d117629b452682c7075a1d24196819d12de03f4172800900ba01a4033834f05ba0b8417184ff039206244fe84d9037d13fe526832d025a216441688a711921c8c1f0895714d1136619689c108c6114c041807f030e076c0a5817f0a46136452c856503a2132c06f8f5089b345642c68a7114ae1c949a28500869f03f44b7832d010634d439b88a706062164485812d09fe06240e88a5713fa163452c42e5871a293445d898101ca264408d84650106020441180bd028627f404c809b03b606fc8c68295090a12441a782e105ca405c4a9894d20310d3e041807f1ede3d440bf85bf03a229620cec2c706ce046c0418d0d06a63e1c45b82e11e96019441180bb10660a5c86a406580ca019c419417180c227040728991011a046c16a808300fe02040b8817d030203ac529834f033a3e2c7c084d907b2072c0e88fb513fa29642e081be89b3020c7c0883d10ee20fc45e811b05aa118c229807f01020ddc3b485650b4a075c0c98faf0b7e02da0cec08d106e03f40ce434f86620cb450e82bf149903f6867884301f90676046883f104e0d3c04189c100fe060429d817d01a2260441b90cf10861194040819d025204ac0c4947d257604cc4fe80b7052a10fc0df918d029a16fc1a68a59205e07444a98a4d06a30f0c1fd434f85360d3c13a419d90b623fc42c808d106e433c421883b033a1b2c3678705114e048c14b806726463efa0cec4d90dae1b4436986d901860d44033882282e301844e0898101ca2644046811b039207bc0f881db149a29644fe8a1b065a03ec0b887f9033a21c4096882d11920f92438c32d1076017441180bd22560f920cec769106e) (q (ReplayFast.packedGroup 6 0x1d3ca1d434f8e920d4a17fc3cf0fa90b963a287b884830f1c1b2423d8fee0f9a111c3c70d6d07b60158019023708dc15d8234820f39ac0f6807f1da600e404688371086020479e805d020e16940418fb308a60064010845b0236421424284ad087210dc04d905120e2062420d84190c2210ac30a8fe10c1a12fc149915b13cd07b608385a5023642142568a628237114c22d84b4820f020479e8e6b00ba01fc769803901063ecc08d8fe10312018400c8029020e023484c8837107a210c8678877270a026c0ea8f7d087e045c076814d02f247420e3c48502e34a6c8ec410780fe3b4c0418fb30a36046c7f0808b285e20f42658877020d046e08d80811e7a020c7d98199213e01fc7698061003200a40e381f103ee170c07689c9130e42647be851b02e1071e0408f3d01063ecc0cc909f030e01fc769806108c6116c4ed85a1152e07a445289a3155e0d340a2902f02de05cc7be909902e3035ca32411b93b2276c0ed8a08820f020c7d980811e7a01fc7698061003200a40c4918503aa4efc7be40e581060e1c889406180fe01840418e9102360d340b880e51daa4c2c08381c7114a45cc57141c794922a9c55d911b0fce1ffc38d8ac3155e157c87b410780fe01840418e9102360d3408382fe81cb01fc03080831d22046c1a6836702e2020474182d508ca116c07283711172065c14a829d1da61adc4528aa707f2201c406834e832f43fc867827904ea111c007814e81cb1f6403f806101063a4408d834d06ce02047418cc1198a03940e3822303da0acc1d781970479088e08d836700fe01840418e91069a0204741818904460acc11eca77234227fa111c07f00c2020c748811b069a05c40408e8308ca116c14a829d1da61adc45287c3048228020f6c11b06ce039403f8061198a33040408e8301063a441a687d9038e05c4232845b1d3a0acc0f6829d1da61adc0ed88a50f8633dc50041ed932a07b4196897d22720f920f6c08314ee22941b191a1151e1d0c4ff81990f71071e041899114920cb488791a1078e27f426c8a44823705c403080e500fe3aac1cb81ed071a22ec5368991149a0eb40e38e9d023605bc534833b0e2a0bbc1358a1d00f6371a0e3c0e502e201fc0308eab072e26441c68a4d065a22ec1d680831d22020474181c9031207444fe8a59037e45642b88a7105ca071a0b8c07f0106018474880811d06330466280e51382261c1ee89f104463aac1c5837f13a2273419683ad02e207240c481d11372276c0df9159047a15c44fa81c78a021b420b8c0e5130e270403f8061198a33040408e8301063a441ee89f104463aac1c589d1065a0dfc4e683ad023627b438a833b0e821f641f088c510ba3a7413f82ef01a205c4094881903f603fc0e3422381060d9c1a68223139a26f44528107221e468419889f513a20f1c4dc87e1138e13660c4819523390f7603f808300c23a448b981ed139a0d3475542ff857a2922172c7d9261645c20b8c07f0102018474180831d2205c476a85c71d9e06642e68ecd0a3616946608cc503ce123c0e48a0314360cb41f088c510ba019409480ff2a2505c603f808300c23a443ec930b15b6041c0b8838b1d560d3455b8abb0fde2afa0b8ca6d22ae29a2097c491268649f2096c045011245f40254127811221f410c411b8df650aa07ec5c303f50186072808301fa0bfc0308987024e3ed47c0811b039607344e889db101a0adc687411b85fe046c1ee8171011620dc42190cf0259049e0308127025e0b940c391a1139a05c42de834d205105c6007800302e10b960728061130e04bc4e08223137a0cc417f80fd0236020c4dc8cf301f6347c6918fbf069a2734083910f13a20f1c5f489c6825f0394030898701fa046c1728cf30dae0e2c26c89d1025e3d4236bc06113810b9603081871382049c0728061130e0e2c4e882e50006010426c8f770b7b519c8c1808a89b30394030898707162744172804306ce049c07e801900520b84077942d2022132c0e8851b285d049e030812713810e062f684cb08250b9e3ce856a824f03940308987003200a415e89d105ca00e402280411bea47dc720406185fe03f4041812700c200e40218e191c120b9c0728397010601fc0c0914b05263fbc80c8799057a0d341a78817114a45644cb42e78106049c07e807f072e06040be80610072011470480050452451480e834d05064d248274061824e0f7404180fd00fe0e5c0c082ff0236039416a8061011a003c41b8843219e04b40c382e7057a0e042e0834f229e1da47c081231f7d0e06041808102723e049988fae85cf3f8c0c48fb4825b1194041809b013206742478491052a3ed47d789531f65049e17f80fd01ca0b540418081025a0e048b9839b1322296452482e720623efc09381cd100e27f48ae81be85cf020c3b4808b107e22f41bb81d105cd0e0609680fd069e0d9c1c68381024f0bfc07e80e50106264452c8a4d14920cb40e883ad1f020f842de88c50072010442e8126869f118c229808300fe05f40c080eb0ac904b607e812d069e0d9c1c6838109b11b463a787b889b30bfc07e80e5010602044c88a6d149a292419683ad0e9213644fe81bf22b215c453887b90a0325f489c83de89b329340728991065a0bfc07e808301f6072c7c083e10b7a231401c804110ba04aa1a7c0fd05fe046c041807f0102) (ReplayFast.packedGroup 6 0x1adc1608755100e1eaa4deca07008a26f45268089157620fc4ff8d3c949b0b1c16480451406353a4dec3ff055226f432b8a4d0c5a18ac25282a90d6e51dc05683d1030e0b0c16382c5159606d40d7831f215e0b041f683350fa6304a55fc62b1499281e55f80ad140d2afe55f83ff094a195c52694770d6e18ac3168ad1137b26f485e4ad1815a0b0c0c383d1159606bca604acb85960b1c0228087106e433c0a48d070866341255fc295157d281e5658045140d2b2e65784391b192afe16382c9157e513a561c045140e363255fd0d904e92aee0228087107e22f416382c5132a0dd4559c5ed0ed21a0a553c2e104612a6e8cb952492e311044b84a97892653aa547c32b17d12a2e02192c89503123c9e2412f853a04ba53dc479289529de290930894e31204a1c4a6d89424a1a4c6c03b1319070e19481c294d3146ca834a5f8b8e54c23a2c7ef0e892966009950a94af00eca264a5388f65012526c2a9283929261e6943c948b0a0c95345df880a177a4acc04923d91b4616289588bd317a44f341e1878607821dbc3b70da128fe24a94c894730434a1f4a35834e47f2518c479281528a623c952e83bf0e340ef4501871e1402513c80f22f1288602894bc943b11d4a5a4a1b8cba430a50bc731225d284622c86869417194c13d46f988ee1be207bc0f70461282632989fc940f0b1c1648a038ca6022486c827a94030a740c9812e93ff194c41389fc932b01144ca808893fb0b1c164827a93f304240e249f58a5e05842b549f18f4a25aa4cac83f10fe26524f6c5150b01279e3b1866093c31a7c2c149db8d36160a4b8c5150b4e1a4c34f94f712e2160a4ecc411255526f602d89bc939b0ffc4e689bc93a3513c8c189c6939b017464f49c785960b1c95649bd85960b2402293f1289d26e689086b093670b2c162804101bd269e02994fe9347011498991b0933316cc25749978c2a469a4cac2c9058a010c10c49918b6a151a4c7c0512351263616582c51307047c06c498182ce47724bfc5c9096925ae297816d0ad9257e0d3853502be05524abc5ab129b1454a324949923621048d849298c6a190a47fc3450e8123b627f95249197043421548c98936119a45dc04b21ce22b22a8c55108cd22961cc920690fb017499848718a2a15223c0c83112d61e0242fc46710bb102c604485b88f205dc063852f2642501a344c28f0d11216608f93329067101c26e854f241520ae30a94e89023100428a848711511dfe2f684168edf14d49fb4737a54a105a391c4730e13183420d46d98a2a152a365c47325811b0e23c88ec8d73064c24785ab0a2a544a359c15702b6031c0c245bd891e026a27dc04d012512de25f850888cb14549bc433d83264cfa0f0c1e106790e1e1c392da88a71ae422c86b2838716f40e193a487c311ec04943dd869a194c9e143cf8b4e51bc48894da8733102403b927283d31d243c040e58e160b6a02fc3330e7100ae52f82bd15a207a459280e515660f7415e8ad105662a041d782bb146a0cac58e805f073200ac59087fd07be0f3c4628663110e1c8a015c39903d22c9415e8ad1057628d41958b1d05662a0402f807f00560064387930b046a0a4c33183cf0fd620045948b0521ee157c4f043cf875e02041ef8f15118e0a744a386c2873307a4592839d13c107b603d826083d30af456882b315020ebc15d8a3506562c7402f846508a601fc3b487f70d020e641ef88c51182230c44f895f1212462c4878745234a2c84594930b114a2a6c0f68ab30e0e0a4c3a482db074603441e781f1160a4314574871303d10e6623284530ed21a0415e8ad1057628d41958b1d05662a041b3836b1566229459491a5226a1c8a02fc07f0fb21b6402f8ab3114a2ca452f80e5164a0aec15e82b3146a2b445408b1d065608fc1d991a512ee25f444391390e6e0d9c149820b04b9017e02f8ad1057a297a02fca5f163a1b6403f83dd07c22314443805f0526082c15d82b3146a2a041bfc32b0e11017e36c837f07ba0f8446088b3075a23144af888707322c943a483531186243c16387d905760acc51a8a81065608fc13887451642202458290c515d21c4c4848887113e260c12e8261007a07a436587071066017c10c80c110fe20920f4d0c515d2020c03f87810a7627841cb8a9b05b603440bf84ef03d2076c25b84bf134e282c57c8a070aee13ea3a2c6fb0e690e663ec880316420cbc3918399274a2a6a391c07f0526082c15d82b3146a2a04384c23f04b90f861d687d90e6d0dfe594837f12fa44e41f089e1075a1f643918b050e122c941b5873785760f7c1958a348e130e742af87088e470f5436c807f0b4a20641ce829300c207b21f0c7d916520f544f081f1160a20641ce83e08db31f6423284530d021e6c3cc86d91642116c401880f15a22ca4582870907c227821bfc37f05662a021f0c1c90106444c559874f075a07a40ed89a714160cb42bc87b912fa44e41ee83e08db3020c23284530d021e6c8898ab30f3201fc36c8ad1065e1c240e489e103d2076c0c189a71416034407d806102522a6c42d83690e0220aa384c08300fe06044f046d988ca114c15e86848daf232c3bf45bd8e020b62280c33509b31c6c88e445b90220cfc87443dd86d2018454d43cf95660d9c54d808300fe2c941d187070e92463a1e3cef9069a3bb21bfc69b0fd6))) (q (ReplayFast.packedGroup 6 0x4cfc219936521ce0114044883f23564dfa9e1c64b0d7a19ba9bfce291cd617e48c7c64b0d7a19b2873c045011220fc43f918f04ae439c7145379a67e02d46f09379193a326c9bf8e610c9601149e15323903619143d99322a78739849dfc491270b0a744b0c96101114dfe05a826b268a2aaa9bcc04508664de402292cd053a39aa9bcc26b231f39346508ca5259a127431588e7052a51d4322845300ee463a9b5cb0502b54da679784331e494b362428089107e20dc4138843259a4eb29b2d33f1bc14d76491897510314d662f087170c8d184e309871b04614cfe05a8045081e022441f887f08723cbc99f935d0872103c80393590bf2095c9ed535d84d64d66a468d811afa4d1624e862b11ce1914a3a80770e7e0c7c9a1c2a70f8a114a99fc04501124cfc41b45e18c8e19142f0861ea67f10e442192bb2109065e1a6819725854c8e31086aa81330a540c38098a643184c30186f6a62711ac2e49470a61301cc21552358ee248d2392c7250e4e1a92981c52f02da15aa711c2e11c45177e10185de92ff11ac4bf4f8782ce3e1a979c46b0b7e4d928d6c6bd0c9646b2972d27525854996225845709464994972856c90e316ac4384d858f3a3612973c34d032d347e29a8d1ea5cb1e742ec52e3852a44d26cac1611b290df61df837d12454b869258b42a5ab51fc9af52c9881a081c01a52c1859a03ca28fc6510a3e22a2956c52f02b54a9e38b861e92e71ce44b987b6a44b1da488c45278906489205fc0bf017a149a94fc335063d4a6e265804aa50f002c9d65275891a226a4a7c5c30a52253a8e4c6f70c264722357c6af0c8149ce9039457230d489632586a6a387470c339520b89ee061c4f652078a3648062698546a3fb0b7c07851f78a3638228e4c31f0472472432051ef830e2602858c4bf216203b28f6c71d09d5477608f8f6ea3a306d42cf51a98c96122445448e9878a1f52452c0531149149e29388e8a217193c88551a5852a114a8d1c7890f2a549a1b1c76306c546861a682faa33f134c7ed519d9fb61dec7df5101942e03d407783392201465e10385eaa31f1f14914518d869a2f0a8bec5a71c3945d629493d4a2e7192c337517188f205dc2b6516fa242075a8b2c16326d124c62c685d88c4724744988622a2bb14849788ef8a2b30e5c11a51578a3651ba1e7c515079d13e6327929e82331f0c2e0881a820b02e48f7406b817601ac08c84f9020945561a4827ca29f05940ac51358c9e4a4a897c51b29c144ae08981c0a25316bc8de5127a7a210b2890c18724e935b6017822e914b02040b38981018e03d40d781b31149326664c8c9d086a35b264cc43908663262654c49f19512aae2078aaaa23700fc08f80bd25a9442e3b9866ea1cf17e49ed50e5942e00d2555d48d288e392a440c8810ce1244e0ec89130a99216e912816308f214bc5188aab10b5438600780dea1ab11e4a9650d390222444a6e50c585aa0382861c51b2a4a51bc478423984ca08e285cd525238e23c2854c0cb02b53fae0b58f878a5e15b212ac62d04a93c562698b6490c7047c9ce80bd10c53be60c585210b013bb629092b32739208645a88209c47031c0b294729b5b134c9554d9982d63656297815695a314d45684d8da73e119a6c2c16d0ad13566a6c8af8957f195c55f4ae38a5e2b8a6a7c52f26d5351e2db822d87b2075a110c22d044134f600d92e49a6b09a416f82309a4f056c16980cd2601348e0c28ad10301347e0da8d1da17a343e011815a9a0f0b840b78cf787e20ea2679c44f08c21a1a654c72f0e6201cc2184c85897e13aa501c045069a280a640c51b0a2a3832609c5a70b6639ea604cd9309a633d25f4c47f090239425a3c287167f1e943414b379c421afc7114b258b4e16cc7f54b21850e1be2561c1ff26b9284623b92f293a311dc34084610ac927362258a10937b128c154865724012656240889b8a4222a244cc5150ca64de23bec26915ad1b56241847f20f11b3e28d85151f490bee290818b02990be6208854c85ef0b3416783a6858b0b4c167815884eb16bc2dc90a880db273467080ad0156011404483ff05920b2c41b881f107e22f44138b21132a14ec4e682fb05f20bdc163866304ea282414f889b1132243c03686d50d9e0b1c1628d1d204e0dd41b883d90ef901b621c843300d9265605680ab137a273417d82cb05f20bdc16382c9008a0ffc044883f106e209c40f8995050e2c944e88a0904ea341c14f8433087201b444d4995964227344de8045011220fc59283ff05920b2c41b881f00b620f487c88eb104e0a0c59489951a3a2b0c6c289fd0552129432b90bd0d6e14542d58441030e1ecc2c14b29894606d44ecc2b3014d265621c8c81190a32a44ec8994964b22f441386d505f20bdc36782c705920b143318d471a4e0dd41b88a0904ea0f6414f877d121e2262590c28713792c76265942e962b1c742784b0f82ca4dfa584c0c702ca014c17080f4960b14e49704af98b5e53d2574c8f329ed2b8e040898102ce548a4dec9cd137a338256fd455010d2b6e00f8033045d2b5e16e823095a3031c0ad4acb8e3e447255dc5d90ad529363988113063d281e1d08151075127fe39793f4937b281c16189bd0c1e1a0c3b489ff058e0b140228087107e209c45e8a0906ea353a4ffc60f0d0609ac118871b0552129432b947725c6) (q (ReplayFast.packedGroup 6 0x3e8425181b51a1d56e68ee8421204e06147b782d72b722d3a5dec5232b6e2ef47618b3f23ba00f481391d9107621447b782d70c1a03842659496977b2ef476155bf8f7e1bdaadcc2f10e3e570a5decbbd23ba00f4031840121063dbc0448837107646a441a88510a2601f410680b9001e02f47d0816d02b20d249a44bbda3ba409cadc8f6e8a4756dc72c95bf1c32371c29184890086021c41c88f32b6a39b43069441030a010c043883708e61224210868d1bea38d4732860d05ae16d420d95c3002e2ea45de951b0ba62ca470455bfab7e371a9abd35709ad570e8a582f105d20cdc32086e1061218d2adfd5b71cb2148c70c80432b7d57062d78994ab7f1224043883911e656d42398ca5194239b43068799082e4fb434045238a46371c73484890d7a3864981c4ff0f03549473245239b8e11c4adf8e691bea386435e864b06ce010c29d8489080246c441b8839237e46bca3788f31946327c3b485f10bee1d1cada94ed0f02169429193031c1156fe73480430912100432586bd237e023441f883723562504a37918f0e4a1d1c2f685f10bee37d470c8043011a20e4479883b10a214ec57c94971c6a327c26582d7017e037aadec34902b556ee3068416967f0a1c3068b3e9a1f07fc89a9451052a0d2468780a6ab7346c441d885100860b5cac580e1001e132c09385ed292d56de72084372b4556d62dc86bf095d56ce29a81b502a956c60da8ad0ab5f031c8a755ad83fe192c8d5887f104e19c4ad5c21906da561aad4c34d2b0d569e28d9234ab47511cad155a5ab0e051c54555a3815a4102ab0c7732ac1502e3b8940aab43003c13e559fa566461aacec2951585566e199825cab331dec2a655978eba1982acac899122221c2ac9d48b1c7d22de45b8352a3c30f5c8f049958a42062c24692d5010e004441b883911d6265447985830d222be2932c4e524c956462dc84aeab1f19f43b3558d948e0844530558b808e562616b80d8ab0f07fc505558595f24132ac1c5d918cd560616b8218aaff010c0208f52824f0b5c093557d926e463a126c081054a0932abdd1ff029155e68fa918eaaef219448f8582aaeb120c2408edca5fb042497e55738752281c0bf485f8f1a1e7c33c885eaae31afc85251678dc6459aab7cacb09b21a0a8cfd19f1ea155b60ad815502be0d7aab5c7a526051e8e3ce93028f231e443d153659076234c9b2900684eb16d413a55698b6e4222ab3c4331add55960b782e1073d05360a4814d001e558e223827aaac30f641b9555fa7960562aaec39701e5556e269909692db06244b69466aab30dec0ad555785ae048aaaacf510b723dfaaa9c161177909461268251063d55460ff8300aa9f1e642e689d0aa9b0b04aa5c3092a954fd61188d3d28264fd29bfc18926fd552e18382ae9ceb05740ac4c13982639bc2d68e74aa9310fc220922eaa8f0a1c34187a125fd533602294cd2a8b1dd48fc4ef383163bcaa20c2872881550e230856caa83120c7a253bf8ca64efaa9fc7750a9948ee2df923aaa7b0624a33553b870603d2a9cc1b1036e0c7aa9bc60f154d54d60e480b6aa6307bc160552f8f0e1bdaa96c5492a4f0d243b483a4a8bb1ba42754c11892214840cc945c9817303c60887eb1815548e0c993b4aa274c2c3a087110469542e1e286b6aa0f432c13c550587920712a7fc789103153a615194e8a5830b4c960526582f249928b5c16522d553d6397872b0c894efe02293bea9d70b34168822ea9d30a9c18f54e583125252a6fc97f0e82191aa64d0e90e821c4c2b6531f9302353c98f8f86a53f0d24a645263859a4a7a131c07304c618cc93154db810a02daa6cc27f02da34f43d854c983fe5142a60c089106e433c41f8827292a3e82918c3ed246152f613f823105820fcc98554b58e7e4dba12acaab1fa101c60388254a967427c0da8fb2a92b0d34a28800f02914fde86793f7014d51fe407930aa36f0fcc160437787b20dda555c0ab1555398e8db9069086a398aa39c51302b5515e44c92c2a2e71dcc8b9477d84fe1df2a26ce67086a41b2a25d081086641b2a21d085287f10e4735543da88e103ca1cd48d1c994b3684084391ccd437e86f8e6c955702d455550e78c564a44a3a86b11372142c376835c9a2f345468b831ea1c7123c45450dd8ee245ca555d0e7259a2aac8434ddf852a2582555d2cd21c6377c873826b008a2aac31590dd11ce193c3218645002e17b4985822f04fe409c3b990c9a19219c2966d0e7087239b402290e308723784044883f23561b0413592cd22320a543b98e3507e24de613f82c0a1c7438c72c90e321ce011480390870bf2476441f864f03fe46ac43f88270ce2086413d87690ee61dc416a8349204e41fc1f881730745438e21c90e7008a022441f91ab1c5239b42fc86c121c5377e9bc908526f250e43258045277e377aa1cd37906f23cba9bcc4391cd610e402293791bc150b68d593c2a857112487c854aa83b4ce42838430a817192c35d866aa80b1cb422953f7830e05229fac38302b14fc616682cf073d4f6e8ec8e289c73145471c53d58d76192c3b991bea2e71aec8b94aa784fe2a9a9e8c72b0e5a206a050c18701414f1642192ba9a0f09fc683537f869a49c29bcc29d25994d96025933fa0fe134c7b750e7a67e439c05a8e58a68b1274315934528ea4d0c85750e7a6f2) (ReplayFast.packedGroup 6 0x44d43ac900f0c2a2da22ddc11f1b1616942dd813720fe35f48438d091f4205fc28d898911dd34261f681b50456029cadb873f052a4c8a2ddc5710a7616ea4d2c187036a06ec0e98d09149a0f5439f834691bf3eac0da815b079616822ddc43b11be16ea2bdc57b2101264e89a8b672016174c494c615125115ee039849f085a18848d8883d10ee20dc867883f12822104325939d1326174c5cf81d5134a061c45480a70af60a543554b9f8b5641fa4c9c073093e10b4310864b0d1a2e7c0ea8187014e0a5415986ab0af6264c4774b9f88e2127c9848a1700e610b4314862f195202042d28d7d210e3e84297943716da0c5c28281af273e029c0ad816d056e4d725b6c073093e32a41f6822b0e7e2d5e95f881b054a1df61e88b42843f087c3be8e411bea50f46e38073093e32a435e84830c9646c441f8839261210b44a088f30c4218bc57c84af2b6a149c35285a5052a1ecc5a1811319424b3473683ed0ef11df610f948d08723d743be8eb293b308448c7477d823e01cc24f8ca90d7a120c32591b1107e20f441c894110ee23cc57c84af2b6a169421686210c5e149c35282950f662d0c0c381d307aa355c829904d0ef352d440d45df85aa548210fcd8b043e5234725421f9cb23b0c10f80590bbe410401c9365010d177e3bc90411ede01cc24f842d0c524c241ff840901024704654864b023e46c441f8837107620f48d588d310ee04dc80385f9009619b433884cb0d761da484383f30bbe3e8493a90810a06170440c8c1b2b7d177e0b68d85169a169415d85df03a91de601c8409010201cc24f9027010e20ec42887791eb63fcc08f958b017200d4127842c8ef3409c01c8087107621448038f6f0072047c2fc958b001e049a10fc21f1cb1133e2768b64843f3b0ca469041043e3dbc267827f023e04dc2768f1520fd133e8208039011220ec42884cf1ede00e413f826b0c96047c3bc90870d7646bc2f68411218a08c23bcc073093e10b413f836704161e7409b8fa116d202f431b80d90da22db2267c073093e10b43178ca90072022441e88771076234c41f91ab04fe09ac325852f02da0b143be85ed0ce2104c3b484cb0ad216945cf85df00f6075210fce59291a087c267818504d6177c3bc8e891d623b147479187261e446a3bcd027007253022efc49f00e6061c05382b3173e01ec09b8b4c899f396481384cf02fa52342ef8eb11f1e00e48ec8197107e20dc14a8827219e2d0c0c394948bbf09aca46849f261200fc76191d9107e20ec8d588d322e6421c2ef864714721cec8ee911516ae1db62088b528bbf0ffc32585ed0ce2104c3b484cb0ad23e842e092e52101133ea46821fa0823b0c8ec883f1076234c81391ab22e6192c10f90868457492c18f82a5014d087e8d5803f00e6127c216862f0c424c246548409204e02044ec85ed0c6e19c420987790eda04dc8ee8f6f1afe35ec26785df123a25743998b6d165208ac10f90e493b309ac323873f0e7635f4176924b13b208c2932c36903a5362e2918d8b1c31148e0548d8b0a46499472c91b30912371c9819481a9021834734548180aa106c9e3c4731cd14c0e35e9302a4cb568c6c59264a63b182ca405265886639026c5c0a9086e362a8e8c0c70301362e2918d8b2b46422e23980550e11403623980550c1a107c27095469b17194c21a80630a461224200868d23a254dcad18ec3263a40346c48d8b24ca422c8ec883f106e2a2c41388a90172561c289851b0692453c7d3531d8072194c03184890802023441f88372356209c4548513263a4f1c28d80630802401cac38a8b069202e48a78fa0a78f144c80481ff2b0e207c1a480b9028e453c7d1531d82f213948a2847126394996040817909ca451423886010c22499492493c7286d54dead695370072194c2448401011a20dc45495a52086226428d904529fa3e3aad6ceb12b4b09ac30a8aa6a3a3148c81391d12b463b0c84191d9107e209c8d98039106e01543298063091210044548513200e56b4ad285ed0836112c83f8fa11132343c0da9080a3a3409c21a80630a4654dc76191d9107e20dc41e91ab21f2420c24484010ca622a428988db20fe2264a8d877b0ce217b4029826b0c86188421284f72082106c20e844b099615347d090810b4a4742a9bd1b320814dc61359536849b128c0298d350466488c69e8205049a4dc2959c52125660bea291c0a90a45574632d8364ab9f10ccae4c4371c8153662658a20a917457c1604523ab92148c761525f836a029a291d5c91cb257242918f6e9253015c92f4523a9b2047c29191b1107621444948615291524a601c8421291609ac3468057083a132c07082d5046a081c1028928a9b357247e9477d8efa492ca6c53d98a6a06d49ec55c988665724ae5c4371b8d572629195c9086e572aae6c5b529f137de4768df6ab971224ae58e411cd2015c30a841b0d7a11c498155cba4b63902ae4c4371c31148e291840f2b4610cc29149d18f322742ab5c4772ad5148e2919007177b10dc71448d58bda2352291c523086e2ef2ae3c257236d57163cc8682ab871834a204bbd977a3f4aadcc0bd151556de15a80a6aaef062c9ce85212aed2ef629195b7177a3b0c8ee81370d1a56e4ae1828720fe1834a2085db210e16dc5b355c3880241fc84191d90c9620fc41b91a9104e1194289851b2102))))) (q (q (q (ReplayFast.packedGroup 6 0x205a5abc039010e20fc8d58073093e10b4314862f2612140c2838409010201548e08ca90ef2421c4eec3f313271e5c4524779a10e01cc24f842d0c5e4c24283840901024704654866307da22943b486710bda107420d910d089e1efc3bc85a0849b01cc24f842d0c5218bc98485070812020402a91c11952031c0da8b29006a56dc1048615049915ee10f8039064246cc46f85d300aa01cc24f840901024c242168a170c5e18a401a857b16ae264a2bdc08700e6127c216862f0c52102402a8081006a2d5c813868d107e20f48d590f922e627742bd4b57ab4a08224c9c5d300aa06048808baf09c20acc4c949dd881201cc02a8081006a127c21686290c5e4c248e08ca916da0c5c0898b43056e08245ab95a50e764d749b545698a424b54246808700224bd2190c21f0c96198c346856908fa0c848208073093e32a4331907f1afa4c2421691d90a0e18bc314883f107a46ac87c89dd1f42146c91a908707da2dd4452858d0b162d0c40b82a524512dd63b4854b13cf104433849dd893e10240408535036a2b444f384668643192c2e988df16ea411482191d9106e20f4190846521f22774a6e8165204d2dd632583ff259a41fc8ec8465106d229640e88190e7e1f1c18f4569914a01cc24f8ca9261210b428385030c5e18a45bd86290c5e00e4043883f235635f4281850719522dd48b9902702f21e445f685690b1a162c5a18bef056e1f845e9456982f22fb43ec856917c6139c3f887f917d62f4c684c3ef0e812dee35d8b759afa421c4d6c3ed0b82306c37b87bf29fd229601c88a5010e20dc3258b75208a26b47c74b758c964b344d68fa0914b198c4c081af1a9e0b3c0d98ca9215e059c039849f261210b4285862f0dc6137c11588a50bc228e419d80f08643433c19089ad08ca3e8a4d6d0cf064249d22bdd08f29ba424a190c3ff00224d7c7c7421f9b160c847268d8b0642087c2bd8ebd16ea04dc7b584830d7a2a6c2b880390c96047c8d8883f106e20ec41c894110a223cc392898d29da1694835892908e214a44d6900128de46fc8d787690e8e1c0c2f88565017e4a8a54dca9b23b12dd635e8b75236220e44798af920d92dd601c86bd1eda17969298af8864315ec10f832116ea371c35e84830bca2dec6fb4b9f800e455a5bdc6bd0906573473245e5893e02042388529286e37d42948073093e32a435e84830c9646c441f8839128223cca7695b50b4a39b46509309085a140c31085e5273e149c35282950f662d0c0da817d0f3a0fcc40c4b75864215ec2c08dc69313001c043458189fe16024bec5d92831160635e8af91ccd0d1e6e4851529da01cc24f842d0c424c2427b86bd090623e4478894111d6149c8908580864315ec10f832113123a2c01c834712fa16d47bb4347807225f4039849f085a18a431793090a06141c0408529286e04dc65485a52aaa33d41f683471836478c3ae86f693130c842bd8e8b13122d7ea7689a591e620e48ec49898b5e3de24bed25329d90c862bd821f064225f2355c5b51d990c86190813700e6047c24f8ca90d7a4c2421685070a0618bc31489890b72330c76a834707da1aaa4c9d4d31685262608f8073093e1ee4310842c92fb087c2bd8321023e01cc24f842d0c421ee42d78ece8f731af4a7688f911f621e44a081d52242149a3a6c5b50b5e3b5a190c11f00e6127c35e84830c961a348d8883f106e20f441c894110ee23cca7695b515f24c2421686210a4e1a9414a83bb1686061c08981d307aa262409b8ca90c5e06d435e89ad16b251bc0be874d06ce1ee44be913907be0c84191936f059a2dd24c4c5a5237a01cc24f842d261211c4850850b09ba2d5c470c637082d237e5cf90808af715ec72c46a791c223922bdcf6f0af63b0a2ddc71f0ded0d1e1f681bb0b3642bc1a3457b9b1641848d8883d10ee047c10f868d093e01cc2bd848d026e1a9c2dd81d5030e029c1598b6a8b7710fc039849f085a18a43179309195246c441e90f910ee20ec4288835106e433c20386630102169484085030b761f6491a907f08e214a423388df014e1684152875d0fa1237e0c381b523e63e822ddc137023e16ec8438b59030a05fc1f981b50d572dec0e78b5e8d4f087c08f91b1107e209c41e88770af604dc2468073093e10b4314862f261232a434680810d761a7434c86a703b207541ea8187014e56dc15282b31326141c28188df0d56342246fc4070cc611c429489892b2e119a353c13700e6127c21686290c5e4c2465491b1107a21dc41d8851106a20fc413811f0cc6420428385030b761a9c05395b7054a0adc84386ab9afa0c7c1a391350e7e1efc80392030c8d1a9e2cd81b502fe2d722ddc5a5010214a4a1b85bb0076047c07080db05aa02e400480bd00fa237c12b89a50b421efc33045bb8b4a132c2389497286e159430887571afa1bda2bdc073093e087c216862f0c424c2465491b1107a21dc41f89411082047c207864b0d561a9435382951686061c08981d503a61fb409b85bb023e15ea6bdd08f0b56424a355c073093e087c216862f0c424c2465491b1107a21dc41f88271282210408f840f0c96362c35d81370af6141c2dd81d5030e029c14a8d7b0d550d1e18f873f0c8e205c1a386150c221e5c1784d7b8ae210ec46e918b076e09e2684c5db16cd2626203866308e214a48f184670cc2) (ReplayFast.packedGroup 6 0x338a426c8f328a623c2048c0910643021469f4141859e0b4c6898b571b650246426884311ee05042428091194e017419081328123050466188f717aa213403f84850dde1b9418282d106260b4c5f9816302d204d43d789b500b601a402e8c9518fa32b46458409006a01440278091191e305c64349b590860b3c169809b2662061c0ad85130a6a32ac6a68db319fa193c3bd811f136a22a25f9c1411a152f561628c7f17aa10e46814bd59a22344c37786e5059e0b344c78285057a1ebc680877b17962f041b48bd4909b23dc6618141109a21cc4888d1717e63444653816302d233ec6a4811f007610e46ae8a2123be132c69b82d701c12fce68586e50dea058c0b48ccb1ac62fcc2da8ed71abe436c6474ed78b6a10e426995991915358e6b184391959332e2778a20972307fc5bdc0472b0123de661814116f6342a0a0c141198606242428d9d172202f476b85b50a364d3ca33800d10d2433c47b84491222332ca924ed7994e295c21c84cb144235725c8cb911b3933b68f584850b6a146ca9288ad199719942a44b91972233ec5c78c7c97230624242804d1722329c2da851b199621cc48881d50a8e045c26592c09723364c5c7c485031204cc42188f1108a47ac02e85b50a364d3ca928549002219944564141861e0c4c0a081bd198606245c8817b050a2e3a5f9cc7d087233b25c8ced703120b3c5c8808f17e53e8e47894ec9daf0d346a042f782f20bda665c843219e25b2061c0c317d634fa65cc187059e0b4c65b8cb90326056c29a8cca9a2f342c162c30f06260b3c169815327960b1266ac311061e0c141898cd51dae345a78ac29d0ca6258277cd5671aad3b5e95d8c7e9c734f3441b4df795a232aa6c2c2d1059a186c11b4d3f894e02da061cbeb018634823dcc2bf29d50c8699881871b09030e0618ca105120c843dc931b19ad1ee62da84852636357c0998845108e219443b90db19da01341f0816302ea340c9bf8d3e86434c6c144830506260b346ae87b914620c8469f8ced026a34a416b811f16c1357e16782d3030e06240c98d0316ae357a5afcb5f1955361616782d31a222d5c6d74c178cc61bcc37282cd04160b5c2fc861f182d303e16882cd27012fae69080a905f6303c29d840701020b441698beb00e600d402a84a70dca1bd427788e71afe36941268d9c9aff11ccadd4c3b823e33d2607cbeb0dea0c4ca53850b080e020416882d317d601cc01a8055094e330c67a8d93236211c429488e7107236944798483049a56d46ce8dab167e18342e087990d0615ac5f7cb2902f92fae6508bc3886e35ba17bc7a505ed2426315842b0b36114a3a8c47726290bee6ab80c388723282060c521031616bc2408039132a4b5400880c30182476441b883d1072433c475889b10ee23cc17d8ef90b061d440eb8af9075a1fac3db843712ee242427e4b9f8552129432b86b496f705ac47c4b6d86460da48c8892a96bf061c5abc53502b52a6e5ea836d178523060b688f891671c1c3a488c51182227c45982db06a603440a0817e934b02f49a748f98a5e0b123dcc17b0f4a0a4417b4781811e2d823a6c045011a280c41b800f219e29a219cc0ef067203d2355c28704d6183ca68839b046118e623b92ff0f3e1a0a2f2c073093e10240409309085a285c317951c8b0309fc3d294d08a4f182c508432184d60a0c30794d10462191c3cf894a849b362c10f8321049a149c75e86bd0906192ca1c85812366393c8e295251c6623cc47894fd107238145cf80868b0350e435e8483153646cc8354527849a0c8410f8d8b1d7a1af432585271ca22be447988390b0246cc72789890add1606293943d1c79149e35e8483153600e429391b30bca41d2293c43900721af42f2903889ff0c2418a83fa868f38e471b424d8642087c3c091b309fe0d1c12680730d56127c21686210d7a120c32594ed11f2250429382951686061c74890b91d990d1e10f83210f0213fc8d9874d0b020d1c6e5458180e6127c2168621261246cc02a86bd29da23e44a08527052a2d0c08985d30a16138420e8639181e01ec3dc44ff80e6127c216862f261246cc204808100aa470465485810a0e13fc4d286bd09062a6ca7695b50b4a426c1f691d9114a20fc3b4942c8b0316048d9912916bd1e0619087811b8e0c843c089dd88723aca4d6c3ed10351e064ee8b57135a13fe27f86bd09061e024d6cb5709fe01cc24f8ca9090656d47368ca1261226b42164b5788721af42418a9b20962694039849f1952120cada9053261210b46ab89ad8a0e140c314862f135927762c0843900721af4929958486430c846c5906086430c8472c48d5906e513a3bcc5ed099610722bdc0c706b2453a190cec3043e0c842bd803923661024040807300aa470424f8ca90c964c2421685070c5e021c41f91ab16ae1de42ed858d0b160fb45a195b7054a0c7c39f864711aa205a3bcc039049a021c41f91ab00e6127c21686290c5e4c2428185070812020402a91c10c961de4ad28039010e20f487c883f235632a44ee8b6d17c6421c5bd866d184a0aec1cb8c0f042230ea5bdcf852b4e40225bac2b316852db684385b720fd1de6325902722e61de25abc0392366021c41f91ab00e6127c216862f2612141c204808100aa4704654864b0d762d5c2ed858d0b160fb45a195b7054a0c7c39f8647252e)) (q (ReplayFast.packedGroup 6 0x169c8159025084238d48ec883712ce210c788851b23c6017404d8187204a14ec3158fbf14da40c42d9916928c1478e8678843090a478a37ec6fd0e6954be3ae87ceaa430ffc44c551d89a6519287ac081094a43d2a07c6e30c711496228940e827304e47c085251de9532619f94c8a7334e644ae54ffa9fe4c043c9860b0d0553fe34286870c1617fca97421b807a01f210ac21b000a0852a75c865111e5252a68c34d234207fc8ff9450a52b194c94a4f839fda0d347c151f58c9e07fc33891f504f553062db85b1212952ee36f86eb0c3d1b8637886e109d552d60848593038144ce204913287cf0f9c39a549f8e9e1eda899c49308cd0396191892b06d244cc072547b8d2a25e29ddc69b12f31edc363894712f113ee0ba84faa6ab101c9dd9354a8bb225448d53c18a6a501c8b281b71ac64f02a29c4e109d24bfaa16c53515a245ac59d460580aa181420d541b9302353c0b393092a0926562d7804513293e8ea378fa2a83325bc46a53e3a5f24334a4c5307aafa53b22c7d2090b1d21a62df874b892a12d234fc4cb266501960c48485017a16bc9ce896f1dda55dc983886910e61d2c1dd869f108e0754a1d9331024201944bb53e18c523452333c515091e199a9e6c2ad21791e1629c853724c11e0e26184c102b113ee23d829109f51b36a5d808687cf51ec36343e38f061b343c242f387ce0bcc1f152378fd631b28b4d169205a1dc481451698ee648da380c70122d24e9293ac3df22a64e92639cd1718df31546378c7318a546a6184831b02792be699893e315f144a60c591a898ab1ecc62a452388f649d2132c1c90a4501c6132807080d7063c03548638076218a592c1c92251181e2da8b24840f181c1034885818e22126dac47b1b69032629880c8929f0114abf41ad835a253a9b6c71319094bde14194d08e8b0ccc3a24a49821229226c4c11325ed043e087936c90670b0c6c4420f808e083a106c047041915562aa8832a6cf020c9b3536180064d829cfc461273d4f2e8a0944ea77b1384930520d891e210c454800d266146a69ce85af023e4832862c4012351276647990c511e1149e2ff8526840f081c3188d1491eb23cc47a9193109e20d407089d900f94e5e479853f29d94e0647380170e454dee35889b924714d9688192a4a6bf1164340535d8bda354a689c6bb0c96344a991c4e5261f015491f530980ea032c21581130f614c0e21492b5a8ea4ad297bc58d256945668ac8232a5eb17e44d152e598e631bc63acc7318e9315662a8c6f18e64b9262ac7e30fd61f7462a4c758fee31d2639c7fd0fce31ca972c7e30fb63142639c7f318e54b5618986f50a15236602288d908254afe9bd8844a55314bc0b38566a5474aac9c5891b00024aa22bdc5390af54a5e8a191b09a9b35344b5527582d60a240288092a4d717b450e522f87b20762914ca1d131e19f42b6521b89964bda8f9ccf30ad5478e0c49468a2e712fc21551578156362a8a7cd232889448629a8083119310244645115a19609f2872c29129214316432884312d942e69f69436a12701141ff851b11524b0a847c89511dd41d60d3945aa01f06d42d05009802e10627d5c5310a66118425087c328521a14358879327793b5e03f8a211b6f486c2c74db585221e6ca144db38b8a51c26c2c5bf0a521e940bc856a9aef075c1b588709ac705a41454d5f88ee4f826aec1892769354e045883f107a46ac87c926b0ce135360bc80c72a76353a6a4c713272d228619f871110261d0212fc2d91142097a311c7270bba188a69dc6dd28b9345e68b8d3b18921fac6354d3b8fd2200462b4d178ffa1fec3f18c4c9a2b19642f54d138ee246fa493c529253a249c466458f880e11c4a1045898b1e16242334d1188ee1e64a1440cf898e043c0674d03809e506a2dec05d0b7933fe3898740912b21b444a922e99f702446a94cef981e02441618aab1aad303e02b826b181d3356039849f0859332e14a82fb890a42b2161c2c305f50d2e29a82cf05a60d2a65cc0af012132b6141826b0c1e08c2647c2d1059a014c11a4c37807e012463e48f982c223e260bc65708ee50825e1c2cf05a630da161cd9d08e60b0c384439f873e0242534c0bd14d10e7e0578cc28587305c67182c317860e7c65680571a7600dc00b81ff01120c0414e8db711ce10dc6bb439f80aa0244377830f059e0b342398c8f053a183414383f125725104a0992af073e1f4467f81db02be07c468a85a114ee36d2647c485006e021c41b8843215a328263bcc8f190d2f0e0288cc28587014466180571a66305c1618ce28697069c0ad42c3858600dc044883f104e015400b834b24fa33fc473843719dd0d2e6a082c3182e367401b82d7090a017404488371086026c0c3883b10a2005c048834b086e1bbc187831305a635bc6bf84cb01be02f466a956d08ae14d495a842a8697005c4738bc28587305c02a805700a200dc00b8407058631e46568c7b190e31dc63e8c8b08e60b5c044883f106e21fc41388bd1086323c32b81ff024e084c2f686810ed2048c1ba949f18fe0d2c19590ed1956239c64a90d7276a08fc0cd934a991f31ec93e8cb0986f057c0a94c17815602425f9c5a712992fae65b818919712f56239860d0d012d468659134936b2d440e68bce91ef0dbc1b58c36818701441478d8481232fac69080c30122) (q (ReplayFast.packedGroup 6 0x1bbc3728311061e0c1437a83130f5e13cc0c282c5179a1db46a58ceb1a02446c68d476d859e0b346018bbf00f61db25abd5d5186e20cc372830f060a0c4c16782d318f2320c6458c7b01124efc41f88371962209c867849729ca537c63f8185173922eeaea88330de61b941888305015a0aec45d8b57008a022441b86431086433c31a849729be35bc21a8c871906329c2fc89a318fa31ec167848b276a25b40c381931bee31fa5abcc79086a32fa45dc8330dca0c14249931929be22ec3278ce316ae17e46994b57808a022441f91ab10820ffc46c86711b2615046d28aef8c96124447748bb87fe31e465e8cbb199232dc66785f917d6192c2488133108a464c46888ba94db328421a8d6e91f309ac11848339afa32e4aeb4829853a010c4b04273858635f20a0c0b3198501e6aec8ca100f202d4690839f00f202b40a082728697210c9c14273a3b220dc421815d9b2e21f4671414188d20c14189849510d212d42e2813d0dca0c143a085a5059a0b4c6908ce31b2636ac8ec8141107a30ec87c8055211603cc6ce84cb274d050602e8571059e0b4c8ec883b107a20d443b821b03aa095c0c381890c8e17b430681411aa61dc45ab8d1880f320a403c40fd859e0b4c29a94b880f34fc41cf840706220c4c07e808311f20d2c5368c9b19ba360c6c3803900ba303c28a8d2f02ba20cc23990cb03fe47646c7883f106e20f4180938127de195c45e90f900f235ac1438bd52382100440890270ed2015440f82730a9633c406a837482bb34bc1a58d87007223e46c180850dde1b9416782cd05a6198c0448837108616f40c381531786057481387af19e21dec60c4a6d869623e41cf82cf05a633bc9728087106e210c628843714da33a46b98aef090a42b40c3829502b6118488392bb1b6129b61618087107e46ac47c82cf059a0b4c65a81590a262fb41f883a30ed229b4a674bed8586198c37786e50f5e57845f684ad299d32d61618663069623e404286ef0dca0b340ae815f0f5e57846558d39205633f460cc2d705263062655c5150b4e533a628c2c3010e20f487c834b11f20b3c1668ca7195614542d391f9299e32d43b4877b07f2322c0af83a295df34dc6748daf283e085686885bc81fb4fc46be839f19de4b9416682d301fa31446c994871942021c41d8851107e21fc6858d331a8233d405e82d701be0364265807b292e17b410a40fd873e33bc9728087107e46ac57780fd07e20b0c16782cd194e30840b98cb507461b0491240fd95de0fc41cf8cef25ca021c41b8843060a0c4c16682d31a16338c6c9896f090a0174a4381731b2e026c09d818701f92bbe1cf8cef25ca021caf18ca1086e35bc16782cd07e21da41d1883911e620dcaf284a9095a14fc2a1883705861b9437a864f1152456c57755e5873e210c16194ed1a16338c28d8485215a50bc14a84cb1b4a402647391cf2011578e1cf8cef25ca021c41e90f9107e46ac6859461095a44641614c51873e33bc972839f18a2342aad1c7c3227d314628d86ef0a761b9416186630f5e021c41e90f9059e0b34af094cf0a96169425684450996568c61e8c4306d207bc62855e18ef635029f8d4db073d1ee616782cd04fe1ee41d052e58072010c6434a57a7e22eb46a04829815602446be439f873e330c0598d7c828b536452b401583fe20a400a8823108a224404d814528a1316662a92e518b1577e2358868abbb183432155db807246fa865d27d21964aeaaeccc0f1a65575e04895d59556330a603c24304bd300e16782cd180e0b3c166836b06de300aae9d0cb290956fe4479292a6ab239c00b929108a2197c20c841b097e498200ac88f03fe4ec400a814728a1185e30b9354a47316cc2db8fc08b2b165491c55bb8816101c226856b09e556be29a95aeab5b101c22686870c3d550eaa186f886bb0f141ae55a397b62f8c2a18bec8dd31ba42774c298ee216dc614558b8082562aa9bc5ab2a6d565e239841eab1746c442980e08057278c0158034ab0b08cc3a5558188f61a02abfcb251fb508ce225844f0b4108161028232a96308fcacd83330dfe52c274ccea11b163a62abec4910c964e12aa1c4512a85040e2be8102aacf0af4518555f857e191a956d0af0c8d415e395872d1029408e307864697c32f84811902c97c31dd43b9905696672ccc59a822097bb0614956817c973b557c0a94b97ab361bec8a487328af31dec6a945758aea15e45ee857d17cd15e62bc857717c115d65cc8b970aea2e72aaad025086e38d2a9dc04129e14e3e9c789db8326145424285b5108a23cc48f809f13b65492a9bcdad123621e40ea52298b8a48728fcc77123f145c6294840708f201fc0bb914509ca48a42b391710b821d649274065890a0ffcabb87b500c951ae02e86b8a7ff210c454809b0a2651aa425c84b10f9495e8689330a3c701149289330a39b26e4a134d43a4324762676c65708f205ac2978289236a4eac34349c7890a06249a7809b0022211442188f119d911164e38445090611fc242902f204a259c7884445907a43e441f91ab106e198c2228a6d895a44624e3d1d91c69111622293ff20591116816876b0eee169c2d98007088a10042028403010e20fc41b8941219e478c8e689c714da40bc6a188bf11ca25dc49983b724ae1a9414c8624a3c740b428d86bd0cca22a4200902f14db) (ReplayFast.packedGroup 6 0x2b478890cb10563fba5f5c0b3277e3aaa2a8ce3508d251c405680b50b4a15447888fbf205a01748ec8837107a210c87c9331205636cc4349031205245a49d38d530eff132c3bf4bcda57212d4a3f902291eb160c14a87b30d6d087e21c901d043e3aac02888f50e4640b247acbeb17da3efc6048f57023e2f348148c031fde00f42da821f1d5610e480e893f14421c7426584ef097e4a44a53902f1e2253b402e88f498132fac604848509063c444b3902e98132fac5e6902917da3efc2da8d451a82302425794ed0d8240bc607d3452061302621c901d043e3aac49f8bed1f7e2f348148d451a8223c442180a91e2201745c7809b1f16061c3c29406980710e480e821f23be3aaa5f6c21f015e3aaa5e6c21f1d564ff45f5821f1d5610e480e931b205a01fc6a28a21127e1c746a084dd08ea180492493af205e1af42f691b31eae02a4788805d028a2be47c5902b02d644849cf85a5260d25ee9e288f0843f2f347df8439203a25ec5f591b31eae46c441c88f3010a129c6a28d4129b6259c8178483043e56d481690310c1a35fc9f692d097d710dc8124bcdaaaa10e480e897b12523fbc6a28d41283e20dc42180ab1e22121402e809d052a2fb495d902e92f710e480e8d451a8240a421b902523b220fc41b88391282210c479897b179a40b40558f11090a017404d809d030e0a545f5902f17db4d548834beb81563c442428d451a821af432594ed0d1253dc2d28445206240ac7c5849b0a6a516452f85a10a0e140c85787b30f7e1a949309258979b25ec21c901d086e40948ec883710864e0481792bb27c925ee814897b1eae10dc81291d9107a21dc04284a71f7e061409b85b5023e436c0c380b716860acc5a6497b887240748148437204a476441c88f3010a129c845902d12f63efc2da94ed205e259c05b497ba7ca10dc8128439203a422c816902923b220f487c8837108635146a0848500ba026c04e8187052a2f347c5851b088a25ec2a3902f099640225e6c055250a113c3c2841a9787202c3e84bbf87220fea5ced18929312e560b6940096bf140c2184b5788c24ca49b9463380ee18cc2164553894a154a536c62b2605295e327921093430fcc40b45538ab2154c2b191809333195c590455589c615522a8c657092e11b42038723254218345ea8019050e0acc15d84170c8e1d642a886b710064a924c4c469083525ee28d864b29da23cc41c89891159185e23980552b2e032430b455b8f1e1bda2a8c55b0aa12416401942682071bfc08189050e691c5619f881319fd15f61fd8351077e055a16cc70706de0b6207bc33b0e2a03dc8a543bd8e2623fa172c57d077a040c172890b12f5252e38a894a82a3054405181be8f7305448bb476d8e2a0cec177412b81fe12e406b84fd226e04aa37ad52f22c61a1a344c4830d7e2662188d31708f2186c36593ed0ac61a22187c4cb24d50b46148817b0f4a47ca162c0ef01e60b840c041418ed2533a09dc13500f2355a09ac13502821ee209acca114ae0b443b68cf5058a30243dc813508da01e437286f509e20c4c182813b010a0b34690811f13422d4c056817f264e32b418842c585a233d43dc80ad05a21db46048a57026a01e437286f509e20c4c042830f059e0b4c0e282c51b2606140bf89a3050e056c2f694128edb1ee405687b9026a11b44348a570eda513a52bc0b50f7104d609a8d9c85a304d46ce8a5700a6006400b87b908da0b440568a6d092610ac96a8587289e4c5441f882718ee0c466998ce321963692168c7b9015a11b425a80b50926125c18882d11929295e3dc8079060a0c4c52b8b5708da1b9437a84cb09d6156446c85630bda1a0422c84b494af1ee41828313059a0b4c52b80ec96af4b0452bc0b5027922ee2ac84ea90671b9437a855709d51ee609a82728913194c24488ee8de701ec6a145e1823e158605e9350862310d46968cdb219635e209ac833016604d453642d19906011416782d318f64cbc0348c7f289e20dc421933116be4ed209ac1351985057627b946a826b20cc188815d2bbe30240228135059a513c096883b11a6104c2f688f91a65057603c86e50dea0c4427883132baa20cc24981350cc60c3c16782d325aa529c21581c5002e0b4460482c502fe513c0ad8837107a113c289884321f212d40ae85a50a8e329a162c313061e0714162813917290b46189830f038a01e4372830505a20b34235897f096a1d042b086f3057e08bc2f046f3859e0b3452b456180f21b9416782cd05a62f742af87b907420afc2f0431186265754182813d1066124c03c86e50dea0b34169831125aa10ac00b92c101da13ac2ac856109690c4641980790dca1bd418895df09d50c4618883132baa0c1409e82cd05a603cc00b8053289e0c3c37788e70fa220cc41f91ab0de616fc6c98da521ba36aa379c6630dca0c143a080790bc220cc24986ef096a0afc23587a718e636aa188c3132baa0c1409e8833092601e437286f5059a0b4c4bf84eb01e602b400b88e719c64efc6d24135abaa01e437986e50cc604d430f827f0bda20cc6618045062211ac43480ad01121db641b8843194205760ae8d208623364caf080450c9e432209ac833117609ac13f8c8f2baa02b415e8b5719860c4c1828135186e20cc33180790de61b9418880891076190c428876d29be124c24b86348edb)))) (q (q (ReplayFast.packedGroup 6 0x352c2d28cfd0e2229bc203943121a2437e3348a60a1a33adc6a18e44a193352c2ed84071b0e297266cc45d19b2352c20383fb03020f140598d870bb62c4c3ee8b1899b3058c0b2816707f60d441df8d228e2b352c38a801f006204dc07a83bd19b11c560168d4b08ba1134203801f006203b486489f31396262c3fa89df0e2a15b44eb80d71ebe1dc47b150c999b2352a860ca6f205329ac3f78a66a03f2b6c2038ffb201f563450f500981da13c27f7cae11a96102c2048d8315b218dc3fa87dd15aa2b3c57284231f062b227e2c97515213efe21190349f170d0c8744f838b1614226fbc1f9154936c6396875510b90b6619182d89b57035c7a94d8f8c7a08ba016cd4b005a363c09d8c789b1f0a1c395872d10bd14062808b3d166a1f9c56c4d87a472410c2dc8fc49b07363c59c8b350fe62b62552caa516222c4c3f78b0c99b327cc4f587ef13dd2a965528b390ff62d02552c7f50fe22cd2016c02d1533101c204948d1c8126fe54c87ed154900b605989bf027600b24dfc45f089a29142038455192234aca3b8d69219602b466c485f94e6299c3f18a6a805b00b42038eb28a0337dc3f587fd168900b66a5840d0812360c01689750a0219f41c3875b124634b442e83150e1e18d415d86408a03078428082bd15b114060f085010fba0af4572450183c20af457041e183c21fac3fb8b4883c32cf43f08b38805b117c2268d831a96101c4df8ab9005a1a0459c860b057a2b641b587f31c622cd431e88ff147601ec4d7402d937e117c2268a45003e360c6a5845d080e00b422a80310ed2217c4f58d87039236ac691818515b214040f0936501e536ae22e8407081207241ec8d231fda38c480d901f030e010c03185b7299e02b421f932d1e1926fe2268d831a96117401684551b0e07246d5885f1b6226fc40087eb0ffa27bc5888b452182348a4dfc67d08be11345228d4b1f1643dc38d89bf21820af456e87fb159d26fe22e84070062056c69189cf13a63e0c15c89be9f17352c20684091bee0ac415c8d2d0c8213fc31a4df795ca1f8c56e4db18cfa072400f845f089a29146a58407081600c48a5870f21ee36c422d84eb22f2274c07981849b63101c3f583d9154a2cac7f682110576290a6d5cd4b08be113420384550d02182c15982bd0576363c31b88ff0d6a36ac1ec87f71c6229046d7c07b136d36ae2038a2b15aa29f44ce869700f6391a6c7cd8f15c21fbc56e4d8f8ffa1fdc5a04d8d8ffa2c426c3c0b5080e3f0a6c1cd4b08be113420586850d0e45b43aa8a6714e61fac3f487e314a229744508a6a9af3064c9964d738cca20426a6c34d029907369039333039a461a6a5c4070812437c8294d4580d2478a125c24b0c693506549836d155134e69ba8ac6937726ec0e5898a9a6f29441b58a6e9a67292c1b68a6e93b316d44ec4d2f801e084a63cc45f089a0a1c63c4733a61603ca37fc6ff0e650676007800b219e210c0ce48df964a237a5e5c29d178d2a6e54d836906de2f2a3a8c0830a5e1d42696c657092e1ada618c5b32a7d1f2e3e593c8833b06240ce41a1834242a22a2c4d30a8a25624a4c9490a9530b699f9040984f30b46188c2b0fc6309a618c7e90ff630c2616cc2d185e1f946124c7d81e631f48a54d1b944224fc26585ed2386152a123d257236109161238245104523be1ff88ee90071d5438788030f5134668a98ce89a1702b48ab4d018a6a128c80742f3a3220bca07dc0fb0762229a1c6c38d228d33f640988fe99e31fdc1ef4ceba5e2160a674c3af07bd337631e868299b714a42b54ccfa67210c2664d35b014d26fe4df89cb0422278a65fc33f19fd276e3978253063d18162398604924b145424285b513b615bc3498691013e24942c149d9890a27642574cbd875e08fc195934a9977195c3584cb98b6e54fa26fc4df09ce48ca5d4c36d175132de23190f496af1e945ab4cb591ce4a4400b910096af1be45ab95429963121456f4ca798c631943f98c469937173440e42e78b9a0b9a64ac4dd24923632647c7310e5e10a22f5c493284514b6238852b0a5a498420b84e308ae118492486290bd600942164c8b8c62465a643d24909ba4824a1b4c8386160c1c0e246758cea19ec2334c7f8f4a550a63ed55d01dd31ee02a847109ca3532231c52b08c6115c293428b82ea0a2a493c5290b82249c2b24c798f421a1a380c3290e011e4e3c3879310b91e863c787a110b931de223866a85db1c6c1764c3b809a058c61d4c7382d20a144c745978b2e534a369d18b222e1edc36984fc922b134c1ff85471222245445488d30c924ac44ac4c51a3d622b49cd854898770a241f04c378a2a438a614c53502a9005602380bd0029306614e9386981355e493e45518aa2300e8138bed843e38d25f5c64b090a0a744b080050002574c9d645519a8a35042a8901d17da40b405a80ad1f7e3c4471a8435204a300c23584b320522fac8179345239e40c43d682b31851300e2a8901d01663aac5f680ad1c6a10d48128493205a3c4402e80b51f7e513c25a8837107a210c87c887d205621a42e2902920622fac91a902f087e18ac54b91a501392fb65f68551203a38d460184352049300e601902f1c6a195c23680ad1e22154480e9107148a513c14a95511fdd300e0568f1117d715445f5901c8aa338d42a88bed81663aaa2a8c551205e) (q (ReplayFast.packedGroup 6 0x101c3818aa30fe629041088ffb080e102452082111fe22ce440086c1162629bc7f980ad0ab233f42e585bf1e06045c7dc8ff900d20cf23f9c70b15b60c8c4ef853b1276352c206840b1f7e156457a81e11f062c0425c84d7120620bc53787f311fe447c4db8ac106d245ea7dfcd4b1ebf2c4c4008b388e072f8456d89df1276352c7af87030ff21fdc29d81e1153e2c347c182110ab22bfc16c8af10972228c48084d69ebf2b6c6a587f90fee101c20481e1161a28ec7c18aff21a240d25f0cadb13be24ec07b802d1a963d7c6c18a2717c13d7e20684070abe3d7c9538b070ffe2c8a7afca27160e200458f4be1964e1fdc58f4adb81ee00b46a5840d080e2b6c5f0861f144e1c5c6c14be181ee2b4c56d89df127603dc0168d4b080e102456c8be115c2360c334903b1ff63efc515821115263d7c5284fbf81ee43f46a54be18abe2b3c3f487fb15ca2b745f0880295b724ec019801f15b63fdc7df839b073a08da7fbcff71f7f03dc56d8ad315c200b46a5840708122b646c187f50fba19a45678ae520763e0c564930b1f7d3fde4ef893b01ee00b46a5855f159e2b643f487fb15ca200c56e4adb93be24ec07b802d1a962b6c7fb855f0e2e1ea45678755203f2b943f48ad89fef03dc0168d4b15c2101c827877320392b6e13f80f714a1277e49d89df01ee2b6c570802d0f5a2f861ce8a5095b7101c6a5802d21c63fdc80f8be101ee2b6c5138ad321fa28ac10890f6a1fb18ec56c8ad50fea1f742118acf15ca3e0c56450f794a20e5c54950e39a961da407b8d831a9600b480f876901ee2b643fa87dd159e2b947c18ac9261603dc7dfc033003e3fbc21182350c762b524efc93b005a352c20389df17c23efc1cb8adb04fe438a56dcd4b0ed22b6a871c4071a9600b47fb901f0ff21fdc3b48a2703c22c3458f8a9f1f062bfc10890d114753fde7fd87711fed434631d84231659407e203840920761dc481b4f83881610247c14fbf9a961fdc53349df9276277c7df802d0f5a0e746a58a6b0ffa299a7dfc9df15b6352a6d5c71f0c3d2b6e07b8d8293bf24ec4ef8adb023636ac7afc397229536ae08d8aa31b560d0c3a087f3880e007c018871315ea3d7c4db8c7d0fe53d7e203840b0812529431d8b011f7e2cba6d5caa3005a289c5938407148208447fa4d338e2613aa67ec9b7080e007c0188af518fa36aa513c40d080e289a08dcd4b081a101c205811b045218f43888aa31482078488f8ac106d223fc6d7827f1c61046e019801f2616046a56dc9df14dd289e388861e93bf24ec0168d4b0f5a277c3f5839d14cd277e49d802d0f5a0e7438787a70eaa29ca4c5c40d080e187c31e8ada927703dc0168d4b13a633f469989ef12761fe43f689f313ee1c3c3aa87a6927734cc4f7893b2616272a49dc9df1a6627bc67e80f713a600b46a5845f089a101c00f840b08aa00c416a8a27131603b480f89f30f5a1c3c27987a7286a275c90289f701ae1fac7b18f5f1e92146c2a489190c9e24ea80fc2d51a6627bc67e80f713a600b46a5840d080e102c3b487e117c227dc1d1904f223e1dc43898f5f01ae275a513cd3313de03dc4e98d4b144e27cc3fb89ea9a6703dc4e98d331a9533f607b89d31a9633f44f78d338ffa27aa67ec0f713a6352c67e89df100227aa67ec0f713a60dec513898b0aae275c018801f01de101c98589cb0fe7035c7ae437b9a9611742268407003e102c01889f30ada1fcc4f783bd26161c4c80440f786f607e407b4567966a2cf43ed8b3881ef0dec0f780f713d507d63f28b3481ef117c80f837b0ace007c01881f501da4c14166802d1a96101c01984551a661cb442e82bf0eaa02d415e82b7154a33f407b90c98c6e1ad2699d30b06f600b46a584071a6602d467e4d33a192352a2b3d01f005a11742268407081634cc3d685670e3213c2864c45508be1adc1588c269a6727ac6998d4aa03f0fc41bd4d8788ba1c4cadd4d3393e633ee3fa89de86f70dec42fc2bd14cd1c56019801f067e544a1bdc37b0e2a33ec69982bd005a1eb46a5885f203e0f142df94269a670dec1c98395138933ee22d837a8e2b0dec0168d4b08be101c22a8cfb19fa51dc38a870f10ba1d541c8471586f6352c016840719fa115422f947719f610342058715072a1e446c385db13bd1c5615e8d4b005a101c67e871507f609bc1bd900f1a664d6280fca5d0ff629aa807c38f21f90dee1bd930b1a960af48604d3384d62b6a66cc2bd12ea34ca1bdc2bd1a960dec860471588be11541e0950a86f71c541ea802d1a96101c19f837b19b233f4864900f208e3f242dc901f052a0a9c15483fb1e3e05b48dd8f94a03f00b422f84550d6a18ec31b901ea01f352c016840719fa1b0480750c988be11545df82b12a15403e22f84070066007c22a82b7057e1ad41178637201e3fca66cc37b067e1d0467f86df25e60d746a582bd14de1f745394391856e1ada1bdc3910e2a3364864833f003e00c467f80f308be11742268455006212d405985d5056e06140bf86b706f6164c0ad50c9805a352c203904f080e1aec82847d1867e0f1434587d099b30cfc6a584071b0e176c66c4cfd99fa1b0435d904899fb411c35f905c99b3352c58987dd16320f145df8a5c872304dc19f8715072205e4a5183fa87231c5419f8cd9072205d42268455219212d408b83d5005a) (ReplayFast.packedGroup 6 0x43a2573c717026a36c245dc40708161c7445d438387062bca56dcdb1060a54ca567c32f06d249d2166c2cd0e361bda562cb2b293e2ad2558c3b3075a2b1216ccab1159e2b743fd8ad8846b0b6411a8ace83eb07d43f487e3162107d60fa8b0c95771c646d846a18fc61fec58c46978d421a5c59e46a18d361a845964a918a7e22a23ebcaf50cd22bc2114c229146500ae01589f289e704ac3ec845f089a101c20586630d02182c27983e287cf1b241f386630d1a52ec3eb4a3b948219a451d402b8066007c0138031005619a44f54a33881a101c6d545bb881a102c16685ba930725d44c18d40944f1cac396881684971034204824a93bf150c84a41e183c204ac570425f8256097c5a449bf94de437c5334901a91a2402485c33312151a5e34b8b30933b259489c890293171cec37b498386de0dac548493b957a2db4550490b84c245243a2490386560eb41b58cf0920350f472048ff875a0dac1ef48b3876651ea388c3bb27750c860e48320824f011c09345678626159a16cc5a505b11226388898a85cf05cc173415183b60542074c28701d10c4620084888187030c18848a58fd631d2451c04127a9228624a92288c07180c97547f18c2a476a3e8c49728450aae235923a80e30aac038407780ee54aa2cbc4c50b2d18ce24e863282571da4095472786da22ca38ad3d111491c0e24e90e6817f0b2c05f46ef8d7a430a345c52b157518f62278faa8643025419045678616507228fc451273d135ea7a924287d700ec4c1438d890656d2126c1c9049907ae246851e83bb1184693412b825607746a582bd205107760ee84b90256097c01681eb114220ba0f5c12b03ba117c22a82b7057a1f4486484b9005a29542088a6083bb04ac1c681dd067e352c12f8727078a0fac0f58d8687d7352c0ee812b04be1c9c19f83c507f60e341de83eb003e00c407681eb977e07aa1f5c38b03d50e366a581dd02560cfc12f87270e560f141fd802d026a31e401983eb144e09fc31e89a70dde1c441c68cfb13d50fae0168d4b07361fd4158c4d715cd04ae0f08d4b07d61c0c0f082b11526078412f8ae51f062b2425c8ac7005a1044569863d0e223fbc51588ff064a267403d812a89fb06647c042b1a6161c0a0eec1e11a96077415883eb959e1fd456c42b183e2159c0eec1f903b907ae52e87f514cd07760578d4b04be1c9c1f584fd067e07743458bc283bb13f422f844d08aa077415886b50c6e1a0427e81dd05720fc438a829283bb07ac0ee4727967a1fd458c41eb89fa4c2c37741dd87e213f419f825f08ba00c48a58a7312ea27140f581dd02b633fc22e844d003e00c40798565030513f66a58df703c213f46a587f1159e07c42b3c1e113a513ce29d84f289fb078456e8df71a95097e12f8d4b0f66159c3f187dd1681097e0168d4b04be1c9c25c88a31202228427e49019a961c9c25c87dd04be00b4450839a91472bd43ee8af08e4f1c9c3ee87df16191c9e59c87e916251c4e21190708e0f108c57d425f83c2352c57087dd15b107866a5825f0f6607822accaf509fb1044593425f9a960f5412f8d8286f7447c560425f86f62d246a5840d081613f431e87110c6e290488f8b2f04be0cac1218ac10e4e3e0c47f82c7075a2c044db80ff114e220c6d7826089fb0dec0168d4b164e097c25c841115e912e6203801f081600c41de871319fe156419d900886f7352c12f870706f612e46a587f7073600b225ccd4b0fee1034205863d0e2218dc47f81e115e228ec4d78b2d1f06447c195872704862bfc55c84b901fe0b1c1d68303121613f2417cb2b08222bda1bdc40708161c4c2ac837b09d503ee07d91228ab3101c20585591a651fe6204943c8e0f352c1ea8d828e07360c6a544fd884613f20f1c3d103c652d226bc411160d0e6e58f841115e10e0e2088b2285b308d480f425f9ebe1fdc3fc8b0c82371c64203840b09d503de38d875b07061ea2016c0f71a9624ec4ef8adb005a360c2af811b14662c4208dcd4b01ee24ec4ef8adb005a360c2af87ff0ffa2c32016c4d715b6277c49d802d1a96046c2af8803046b26fc40087eb1631046e16c839b04162b6c6a58033003e4c2c377823502361c4431b87f711fe2cb454f89af1476090c191836f0e0e01ec12f42d9a616352c56d82571206078431e839b0416277c29d893b0dde046c3fb87f905b1135e56d8d4b105e1c0c26b81e08e072b6c6a5893b105e0e6c98586ef02361fdc1b3820b0066007c8ac87110c6e23fc4d78a9f14762cb403d832d0e0e301a26bc63d15b6352c49d882f07364c2c377811b0ff21fdc10589df0a760b6654f8b0d163e1c2c16c85591f06228c5788aff120212e426b46ef8066007c6c782368737277c49d86ef0736452c0bc876c87371bbc56d89df127603dc0168d4b1b06352c2af839b0e36453438146ef81ee352c3778d830dde2b6c4ef893b1a96157c558ca331b1a2c32519c8010ffe2cd2381c70316321f9c58847038ffe1fb45a246ef8e061bbc481c93b13be157c56d8d4b1f16240a4dfcb3d0fda2c32481ca3b100228ca417c72b13be103420587910fe70c1487446ef8e061c3c49d89df0abe2f842f68adb005a352c20387f30dde34a43d4839d2b191fce387872b081a101c205879110ba200c3ad89bf04223fb41b48ab10fda2b12381cbe115b6277c49d802d1a96))) (q (ReplayFast.packedGroup 6 0x102c02f81df044a53d437b87431466082c32287d908be009c22a803108120adc35b8635063608ec85b824b16662d1454489b10d361c4403d84331ca9092e199959b111608f64b287388453017c0e181df044a040c50f4225881a101c15f88170e2e09ac30f41f9820607a40ef805f080e00cc00f840904ae08bc9ac8817102a07e4112943d016617240c289c4844b102420682570386101c0818033003e08bc322805f08aa117c0ef9359102e0adc35b86350636187c38e8031216e03ca081c1df03861034203840b047a1c5c33e861f044a53d409a86f70f12440c0ef81c3047a1c5c20684070cfa017c15e81e30562102430f82250c8a115422f82b30d6e18d418a830904760c6ca7a840b026a1bdc3ad87890502082c11481e90fb2040c2e2943c82071024205851103c611742e980ad027a0714691810304962ac44dd912c8563102405a943c8497092c516410395ba2b1c5648ae502062812125ca3d145e290c4fd8103980a040a11ec1df00be0af440b41e983be017c4d081df038610342038033003e102438b879b0c3e07a4135827f236e04d432294f52a5253a485941e9881a102c189831d0f2d077e02f8d4b0a020afc02f81350386352c0f4850103f2097c22f8455081253d40ef82b70d6e13fc26b41df8e2e10342038033003e0e4c1c787a110c1070e3fc81df00be113422a81c3096a155c2e4825e8387077c02f823d0236070a11ec11b04bd07d6329909283d307d45a286a11679078e16c881b1a95077e02f882f0706117c22a839b0fc6077c0f48d39065e0ecc0f1868d0d6e08f420886fd12b6462c3db874f13c60e1c52a423d87661f8c57586ff12b6462c562838714c107a602f845508be0e440f1c647049618fa0efc38300be20bc1cd87e31a96070eaaf881681d33074729843920cd017e02f845f089a03a434084070812191c15d89bf291103a620381c301d220cc55d40e9838620146a580e900be0e6c3fe8382838703a41ea805f0e5a1134206840b08aa12d416c8d4b0386077c55d879707360ac4256902706d225d44f141df88aa113425a840708123be46be41c38e5a1d540ef805f153a10440e18a9483bf103420582cc838704d455d40e98eaa017c09a8abb1a72201c1ae87f92bbe03a41ca89d681d3117c22682bd0d0a1eb202fcae7081a102c02f82d501d20cdc1f381df03862bcc38e911f11760e8a0e1c1df07ce0d9c02f80e9066e360c203840b0e02070c0688b1515e9070e02f80e9066e360c1f3836703be078c19493a512ca44e467493a512ba243c38080d10386082c2068407081207a430f871d14fe42d415a864483d3103420586630c1613cc1c5911f0e922ab20f1c40d080e2b84563871d274a070c380895d0416034448784f30c3d077e1f3836700be03a419b8d830e1a078c0ef8add274a1c044ae84d3121e07a44e98aa9070a29420efc05f01d20cdc1f381e30e1a0d9c6c1832303be2cd49d2895d2262243c16d84d313d607a455c838514cd077e02f832301d20cdc1f381e306ce360c2d282f324ea077c9d286d10e020ec44ae896509a6035c487913907c608f433281d52b7e21d2179c3230e1a0d9c17989b10b262314461889f121e0b6c26989ef03d22af41c28a6a8b2733a41ef8a89076228542c98a4885e70c8c38682d52866035c89882f31276230c0e58ce913de2854544859302a1078e1b38d8316821bfc380896501ae44e44db89f306522b841b382d524ea24ac1d88ac114320e1450381e287cf017c07483370b762b841f3836912ea2b022ddc3370b751b26203840b23d916ee16a898307cf102481284351c690cde406812b82560af453740e9954a352c40e80e9057a2972074c0e9154a352c42f881c81d312b45528d4b103a0fcc5528d4b103a115422684b500be3364813405f80be04ac074880d04c3115422684b50ff103a602f812b0e5a03a41f38a930b761d843de8aa9066e2ad469b8260866f102419b43e781d2017c3648aa100be03a41f386c982561cb420485bb0f7a1b2419bc33727651b2639685bb0ec22ad4130836b14950cde184833709ad0f9e02f80e9148e04ac3ec832f0df61cd41f382bb14490f9e54f89652272240c7e240e980be03a4549836707ce0aec52343e7954204ac3ec840d0812191485a81df14e903a61b3812b08be113413080e887171bec19793990e69098609587d9081a102485a826115b22cd40ef8a8684c304ac39685bb0f7a092c204840d216a1d841308a7d151229e4511899d0e890986204840d02561cb42dd87bd0c6a08ec12587bf0f821d843ec840704c22b7451586fb0e8a0ccc4858b9712c610e4105894707cd098609587d903be2af451e832b120623144638a6b110e251c11482610cc610e436441df8df60cbc68c873480bf1cb4206840916822a8c2dd81df03c2360c57087bd065e0e2c1b38b11216a092c5468a4119d2454c02f4b1188be1134074cab501d208a21c5c38b156a4ecc19b8644956b1c7c22f840d2b5a089c322438b8e5a16ec0f087bd081a102485a863504960c249d982c083bf1c7c5a0840d08120cd41c58367223a082c1138a410c8a42d44f98a8d03be52c457a438b866a0f1455a8d4b154a07e41fd838b21812ad659c844d08aa203458984b5095a0fcc81349e3955a104455a49d793ae10444f143538e920eb41a94b0d901e) (q (ReplayFast.packedGroup 6 0x7c128445f803e4f0222ec01f21e9115600f9326889b007c2c44423803e305a206c01f0a4d088600f82208817007c5714409803e2842203c01f29cd0ff600f875887cf007ca1043e5803e4d9a1f1c01f21d90f7e00f8466806b007c01a43b58c961af4021941f237e20dc41c939721890e8e86e89370d110e6ea758844872714d4aac8c288723181c7f3438b852a065a1c3d41327550bf632782fc87072254477437fa3124b5a199c6bd06650dee23c816b019a50521aec4e30c22287219bc61105e10cce9d1919514ad0cbe4798329a326295a191cc5110890c6e94c9270862755eca28430d8a2a169c2a4430994b244ba165c2cb1c310c1600f90bb08e21294040841b083218242a9855519290bf64408b908497007c32b847b21ea129403f8c170496118c313958125a2473465d42f38e5e5012172c28529210b6e32b84a5173e51dc313824a85b3294c7ef42cf85124f9a166d3470b450b2e21b8fd085934dbc6644235850632b497b826b046a0aa4a4542b18a56137426442658a525032130c1ff0c9e0ed489a425f8d821dc42d991d7095d092e00f8657094a020423b8cb725bd08f614e95d324f908ee0c381b5230e3e0211ac4a50cae32b4154828304d61adc160875526e2201c89e4229803e031c02a8034843b0b24165881e83f30664247932c83d302cc76641e7936a073c0e58b5483c31c7491641c38a364612084c177146201fc297810882a30b5c8708b7a822300fc2094109803e031c026916502aa22140e28c8302120444982821d01d903867d08f6f1e5e4be484040dd81c2000c06e412b80d2122c9a78003265d029600f81670a5e031c9d58885130211e402693670ad602942c881e719064bf40e240ff88ee4c7c3d28f8681cf16bc56f4033a4a60e32016c56316a9009e9658d5c803f00cc00f802d080e102481a80270b8a173c8268fc3090e390403180b3015a3acc78d80391af100ce2268455096a009a018c1931249009e54c801f803e113422f815100621a0409581e1080e102c22a8409004e1fe4130863b101217142e4873b0d62522428484eb04520e6c2ac882f0d2a19a43839070803f007c018844d08be0544340840708125222015cfdf213a064c79d401f84c204ac00f803103c2009c015873f03ee04f2015c01f00661024018812b03c2009c20594a50e76289c0a887d90626042442e802b164e2bec5068aeb01ce2024172882e81cf05445758afb00622c9c09581e108ba113458381c30aca15dc4ef4033806204ac0f080270e7611742268407081613ac27880e703d215aa015c03108221f5a00fc03102560784013873b144e102c204801f0a121434189885d0f7e20642e287f8803f054401889bf02560784013873b0fb2007c5708a41136e2c9c580832b0bf21ca407f802b04ba221c44488c500660f7c1f2885706ce072c1638a1913e61ee45604033881a102c1d983ad06f62d22015c031148208fc1598a8c803f054401881f9046a28ec2fc866915fe1ca407f812b15b20cc40a88031137e07843ec8033003e0acc543823f075e0dfc89688830396229c509802b058e34c48ac87b9157108d60a88031137e2bec39480ff046a0acc5414235806204ac0f080270e76289c0a88b1f146e2b4c09a885d08aa102414a8955046a1a6c595880904c108d68388da3086a32f2015c151006200aa114c15115da104458d415182a200c409581e108aa1b244bf87f883d317243fc4151806204ac0f0845f0816115420487f9004e18dc13088090b8a1ac4284815116022cbc59c8b490d2a1c4a0a8c45f0ff2009c31b8455006204ac0f0826110121ac42e785c512fe1cec2538a270fb207a4167885d0e8608a40a88ac715da22cc57b41518692102c2048509006204ac0f087d9046a2cc456a8afd076625e41728a0f02a21a6c542415182a2279211ac40b08121424018812b03c21f6411a8ac911662c0a11ac3fd0812108c8388fd120d641b434a848d0d1e150426989f711524acc7b588371f36513c0b18ebc8453102c204850908be11543588af1167a2bfc596842305ca41c45098697150e05444f541e988be009c018812b03c20984404873b144e11740f441f9935e19a44d4412b804e07e4018880b025507e6018825f04c2204c01341e98ece04d442e41df9cd2046e7ef811f1ef500c6018802680bf02cc767403188b61c3c56d81df261610340fc872b08161c3c3a083050f22046c6a581e900be12241ce803083bf07e439581de844b02c476641f98ff207e42268455101e12d20fcc1e91006352c11a81e90f5a352c401855f006107a63fc845f08aa07a4013870f101e352c25c81f91b6208941848307067e0d0c02f86370cfa1ac416080ad055d08960f48b0d004d07e60f48027101e1fca0f4c7f908aa508a0f1ce991d92099475d41df881a102c09a87968387117422a87bf0b39040e29094e080bf34e41cd87eb105d00c64f589d30fd627da013c1df026a1134081845f004e1a1c3c9831903d21e1ca7a835f00be0afc0f1830d063a1e643ec81c308ba102452282b11596326405680b30b8a071469189d3139627bc4e78ab1159d009e09a810303be1f640e1805f081a102c2048225045207e438f8a3329ea191410586f70e86009c16090b30d1a29ac199823d111629cc199959b05fa25ca013c1c3045207e438f8135081a) (ReplayFast.packedGroup 6 0x229e35e881b29d915ce459806b2b9e496c02b847f0842230c73280790c2a286c13595a50836469ca7a8e351bc2112c228926f01560aa4453864f0d6e255416588f321a615ca461ce6502a201ac45984212b9e37d48d8883d21f23784154861504d6469c32380ab09960b2c2da9599297a15422b9c7c90ae522ee8d88df4916701acae7925b1cd1229e41c808b02a1227e1359378912b09ac9bc888987e202da443c15108fe258486b800521e1220ea0b91b0910311dc4f844e789ce4dca433c2a9094201c4135937907de0fa417982c8860b015c18248618fb2176242fc4a10a5209942e0879d0e62460208cc1ad07f24f4413288cd023206a439f8713a9d2293431690be8dff11dc37f46c98a3649320a8c1512b9517de29490b88adf006ca4d45598cb61c4a280c5190ab101ae21b806a89d7173442f406b80d605446e3406b886601ac5de446788ce09ea122c769195501ae03582452b92140421b804300f201a42b78e69047a39ac32b8bd50ed232ac275456f8086022441b8843276a061c41f882700d211fc20081ff0c9e207ca2888a901720d240a1851302b63822233c34926550ed62d3851509e50c862d982618d8232c2122c06b2b9210dc02184211bc239941228e6908e6098432b845d01562f5428982cb0ed216d4a6742619a1639aa122c04308fe1004210941f076a20fc41b8839104e23cc73582a901560b2c41984671cda399c4a98649115207fca28851b0692347c70441218946099c13782c8817f02ac165406b817e1084165806b0642024436482db086e3782035c421059657241908471008610841658089107223cc41f8827012211fc364806b086e37847348e67010220cc1f38e6d0c92233449381b50f3a07fc13d856f1c1101ae0218089107e21fc346883d10ee209c41d84010b5e10dc8d98ca5194637847348c9f1bea1294154885700d6005c0538187252e075c09081ff226a098465e928f048915ce73b88331cf502fe05f84770bee01a4021847f080210dcae793f30c1a37d420d8a8b00364cb405e818728b6382205fc0bf0bed087616b80dc817f10dcae791b300d2010c23f84010842022441b8843276a061c10e80bf1cd237d473686c1196216b4733852912d206b492a87c9021e55b400a8e08817f46cc6518e691bea02fc735421d830e010c0448837219e46cc238813b07f217349e88ca31cd237d405f8e6b119a399c97c8e090a5e0584a2d8d950ad6006c066875b250502fe0218089107223cc41d8851106e087441f91ab108214ec57794ed0ae602fa42fc60d02760fe4aa792d127a24fb23a3c1971ddd17de21b85f1815637822b7c34d0aa112ee84c85a7213d083e2b78ae8817f51bc8c793c30e8e17c42fb84bb017e083a25dc4bb26ad1e1e3c3881690bb1c84277485788e2129404084190836138c3008c8690671b04ac8482f8316070a412c7f703b113ae239860d09d6006420d481b8c9e2a4488c4813a53e365235ac4a100d2210c46d809d276a0a540c386b524f24952406c6c1101716b46584809869202e4a3948038b4e145423f8041236253e4a678d73106d1fe632b89528fe74a344a944c9899249823ebc4cb0a9913ce239860d17aa486c20b44eb8cae11cc3068bd5082e106c38c801d09e613ac73347c1a62e413a3dcc55717a91ede3e686b68f4314dc0ac47938a2a169ca8c94f68f13390c51a8e488e7701a439d47818a12568a39dc73b104a111ca844759815e0b2a3a7c5b505951d26031873a8e8b011c39d471f8e3e28723a1c04727d11cee05e81ff069a208c433921486ff01a41bf47398312353239ac28502ea263a062d1fd018905460428421015e0542284c4a10a111c4e29983de8e233e5c3b7905a8df7128c92f460ba9fa56c429a81b526a5163e04a80b682a30544ae591df2b9d1426299865f07bd0c3e284830f2b3114263bd8c7724990c6618e8319037a47520a8d5cb0a120b2c37d84330b1e182c5de95c900a21c44a918845086e213c43d893f236628842f68df509960b94023815117d91c4621b8e668e1b047c16b8faf0e0f05ac5a74687823e3b922c7c4330596024438687070d0e572402882e500d211fc2008437094245c403f8529194a37d41ae80150b1e1c44704468780fe14a40488ff500a20d741728551086e32242c784dd0d0e0dec6ff471189ba0dea386c433012210dc72080a919ce3b5a383c433012201fc2118da11dae413a380c865111e053237fc657259d092e32b824b094a51da37dc6fb0d9230645de46fd8f022d3a27ad0ff126a13d48c746fb886e39aa368c60d2b891b2621b84a70d4339ac6c58de08d2f14a425183de8d2b1b043b893112a4919565a890d68a13142432a95ca8d1f31cc2a8432f865e5492343cd5d03120e6a33ec00f16f5195616584330a02182c21b8e691c82195463982cb0b6a2fb433ac64f0ef6014423a8a210836132c2f692452b31195603489c71c11187ea91938929b9182e21b80a91bc118260da8e428b77132cacc459d82c6164e0638591910a0f922c4c4cb27f5157e250947923a5156632a88ac8a4f0e141604509ab9610cc98d95c88a0310dc73244eb89420ff427544ffa2da4b12279c6271a2913ae250947721e60f7a26bc29512a512e613f91b689130a1c3c7942888cf32ac408866529ed118e36085b315bd007e00f867484a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108a0ccc1990299101e32b947708ee0f7c203931d0dfd06663a8803d1332066421c92ed27020a548ec883710860bec3a38f0c83830a549764199893a1d4423b82a908ba02ac5a193c907a2070408994a6829b0534714814d01c240040a6843927023fd20a6c199029a399222ec49d08b905360cc814d08724e04825445d855211745a18599279113ce1a187f88333053439d84f31bc2225c0cc48b3a68a39b244bc04325da239c14a805b24a25212279c199029a127444b85a70a2a18ac65d87b30902476441b88eb09e5229e17d8f1a912f053424e865728ee198c16192ed270218ac1538cbb08724a44a3a90af0c8641343e4850322d91cee55f814c8333371c0cc89dc89e715fc27b929083334e040a6c14d01c241aa0a6c7090332010c44384f30872195c25282a90d6e0bcc5cf80810cc60b0c07080ab0c5a0b2c2da8087107a43e439d9039137a1f3481f812105921fe480d814d0eea51847c647f9850e52fa39dd2ef17aa144c0a0473782821a02279c887008610e428a85a70cae0384043883d21f213cc81a4199a87a038475e873b03320384726906d1e4a476441b884301c212148568295206a195c25086b70f921fe423992a117aa18341438736910f0384726419981c206640218439110d066624080e10086225c7278f271f3a01740cc932c912f038402188870a2a169c32b8f9b23b220dc41e896f21f213cc78b48879c0a1b346ee473ba87a1cea3a4c4391c9d1cee39d80e10e9240d2402c25700f91d26239845520d91cee070873b20d51d1602e8d788e77038439d948d1c791cee28a85a70086195c044883d21f213ca384c0e11d791b6643a887310ca210ca3446c599060d4235ac5b7031249ca359c4d302a2268a350c827219e1ce206fc2d701bd18f62d38515244253da2b9c0e120c10dfe24084851e510dc632b84a10c7a0f7a146c28d15ad0d86341941327b9037e69780de81c30384167873a846b0b6c11a40e181c24b6439d429f8d42056a0a8cab30a990386070828727ce1cea070c0e102a1053615481b506c103860a6829f01c10d862508535279225d4359429f8e76022c32b8bd50ed211cc22a860d00d620f487c908100d641fc2b986d8829b01ac0a68ec2847f16c4116414d88ee0384297845d00d63cbc070865708ee05343068bd5029f14bc20d84170036158c9d5414d80d2053423b80e10cae020c1f3806b0842053c41b8843114e3f4c998944a829b0384035814d106e053a0a6c4770a5e1174035814d1e5d053e45993f30d69053623b806b10864ed40c3945b00361c241b840e1910e0384845873a81c303840359027080205347528e891d8a011c28d87491b890536070823f029e12840c1806b204e198c34688b3107e20dc4138843219e0dfc14f82a927920d840a6437f80d610040348d5d1f7620147a7414f894201ac81386570156053c45988371086433c14f90d70e760a54239860d17aa105c4a993c90eaa4a9214fcf3114d23b8a11fc0e1030601ac346837f0e8a0aa425293c901561ecc1b0823f1d8e3a247628e9b090e16acabb423f80d6409c33188b3107e20dc413814da19e0d34973814d17922eac1dc86c50576250c5d08897047e0a7a070c0e127e61cee03583708d6b513c04680431fe50dc6a239592829f10047528e891d02011c05e834d03fe1cea070c65708ee03841f38081016e195c23b80e107ce02040359027027606b42e1910f0232053c7528e891d023b2c16b834d0d6a2adc55788b910020dc20a7c65708ee0f9c040806b204e22cc41f8837104e433c35a8ee31e0e02f41a681ff2ac6053a35ac48b0d6922ce04691d9008601046f6474580d6409c459837f80d6409c20080690e8a01a4035840106fe402cadc8f7281c304ec035842105b603849f98927118a3e82493d3691e3123160a8806b08420dfca25904486ff0dfc4b78003258503860358fa102760b6c03590270cae03840358bd50ed23cbc035840100d21d1403588c51cba402c7b980392aad038609d82db00d6409c20088b300d21d144a7808d106e433c07048b39d023ccc771852111651d167528ec71d1214843a2492598a221d2487c50922da4aba485c47705e21c843cf856c918f02e4a0146f985221be227ec19309f923160358fa114ee3dba461d44f2306468245dc5ed258922ce1a69240914f3f049989044910f01ac7d04805ab723e02401c34d03320c6a350c975279115ce265841689af16dc7e9447f8f921ef42ea43338106031c01a41a3900a509a062c05301e6474406241519d8601ae21b95cf00d624a473281a31166573c03584d702a256942a883331cd5054626b88b302a211fc20088bb107e20dc41c91ab11e6230c2b986bd1cd515ce40d94f889af068c0a8806b19de22ccae7805709ae185450d826b2b4a106c8d389ff0aa2112c937864f110e471414a86c112aa39b226bc06b034622ccae7805702a2185420d84510ae61b046fa8e6d1006193c73384d7110d15ce03595cf125218548d3826b0c8e352402b841b0896068c03488b302a211fc2008df5100646c4a7c864f1cce20dc2d293fe834701acae789291166015c23f84a7080215cc4538e650c2a569420d8e351bc21a8422781a3225e3822453c06b2b9e24a47328151117620fc41b8839235623cc03595cf125215cc459847f0802229c73548c39bfa) (ReplayFast.packedGroup 6 0x1fb46384505845e345c62987e5189d0f16022945686f7057c0ab42ada5ee0a0c307826b04db09b4811428d8072011471f41a5834a1fec3f48bf083e715940f9856c846b1514887808307bd068e225935e81c3129415687b68197183c18f82390519007e06581a30cc603841e28235003d032e282801f0cae032c23b8a44867732a4970423b8a560dea0d5c1ab04750bde17b833a822b01d408a44d78fee186222fc5b309ad0e46251860a83c31cc40f0438f8936159a1bfc53126c508a6041822880cb16bc03241cd80920732162c05305890cee0bc8b56866302042a9427589061bba0f6c3f91935076e041845e8353124494a41a1866207b2065c1a1003e183c33180e103460f1414192f7195a09ac95c94130c26457c1c781db13fe014c102926304ea403c3d580cb026206a43aa85a30b4209a40f992dc84eb007c307828325ee4ae440382b72791032e00f82830c1e4ae40d092f7195a0e3c0ed80cb201d068628281a084db4c2c874826d0461068600f860f29c6198c07081a3078a195c1418a4525ee32b413592b9282611dc1c882c113fe09d4151902326160cec3cd831f124606841bf81a912a10dfe303943d20660dfc2b740cb803e09ac141860f257209d497b892301c2068ca718657148a11dc3038d3d2826032c73a85a8819703840d1801f29c6195c52284770c0e183c14194132572198c1e280cb0b51181e8318749206d16a62d48ebb20ca41a481994cd204d16a61bf856f2896398c21c8dc3299a38ca2b7cf171f1a406c71e903900ba200a282d2d9003d0f161618d6a84e715bc071885c840f0b2c7e741a3803e198c2d48273093a18ac65d87550cae26e4a3b860f040e068c2b387c304721904985870f269a2d7c37b41a3893a195c31589b9197651dc30792ed040e509c0d18905100e1abc1e2826d0472141466745a9a5ee007a0a6c14d0c0e16a4ab48fd68ea313f47798efc8e8f1cec78e8fc703123e4a39dc4fd1df6062c77743578f1e0d5c1d0467f98c619fc6324709807e01240228db8829b05346bd8fd88b5316c42d48fd48c0f16e430385ad1fc91be66338c650fc2311a08ac50502291a1600d8d6c8cff1f6c633467b808a533a318cca70c6231a43fe8c4a8c631fdc3fa87ef189118663ee87f5189915ce54d8bb917820dac5dd445d83664f32211c0c705d90f363c392d3102d0da647b8c3d06d2310a1e2c81d0f7a4b4a1dfc3d1079a1ada1d3c83d10ee075a1c8c2c1055202da176cb0502a90a7e5d98ba9175509a638c8c84845f345c8848c630fce311a0edc2a727921f1489d41a597ca1f8c5f340cb8cae51dc14186830196076c0d2822f1a7908de60a8550844f315462c8c6f114a1fbc62b41db85060c1c13a82ed044e1a0a0d2c283070e076c1b040cb8196195ca3b82830d06504c118822f054e069414f422f8472248c0d040cb8cae51dc141801b005e032c066822f046e1864134823929d21f2a1c3c3870d0509d61538274859f16bc70d4275a7920f14160424b84420bb4341414d84ea0e4200fc14d0ae6007c167824a874b0dc418383bf224a0ea21b8c3a7074a0cd489242cf827618c2125c01f00fe11ec98a814d04960a446da83711afa19ea125c01f00fe11ec98a849d0c5632ec3af865728ee0a2409d934508b9053634280e11c9a053400f868501c2195c37c86630586092c03f8423015e33b414482cf059628c433f84391eb244a47c6467f8cfe3db47cf81451e511a1600f866305860534318c07f08f64c5424e84230cae0a24a1494771a2248f4318937a8a8b1d941af414d803e198c161814d0522151433dc47b0cae01fc25083df0a6251dc4874545803e05346da829109f611ec0708685182619ec7278e511be614549f392af285238f42f687690a891a1600f814d0522038433d870927ce1a12384c67b003e0534070829127ce13ec05780a9059610e433f8f591e2e1bfe08f805d272519ee00f867b02990dc624e83708cf701fc23d9315093a36d41b8c6570c564dea0a6c14d110e198c161801f0cf611ec32b807f09420f7c284828928ee0dc233dc0e1029a007c33d82cf0d0b10e481b467b803e11ec14494290ed203840a6867b059e1d6433f88711222210c43e84391e2d19fe21c90388cf702a400f422392ea088c1af437186e211722ccd1bd0b4e55fa2cac3d923191176342915119e50f86026816307c10d962da917c829b198c161801f00fe127432b947708f60a2498a8cf307fa1a1438b93450f5503e61e8942681a70d9c02e803d03fe476441f883710760c0443f881f106a0a5414d829701a6095c44482c081a707fc01e919b0426086c069832701f2547a00fc01f029a15ca00fcabf003e04ec143849d0cae18ac4dc8cbb28ee239c948934528ea008c01093390b2a42bc1f792690c86191405b867b06761c0c1d0895f0f920d92203c7d90ba1007e0a69027093a195c31589b9197651dc976813b12ea0ad44739291268a190c32293390b2a4c2c19f8021003e49a433f8c1483331dd46a383d9030e56f41b9414d81c206640a6900085b7064c11f419981c206640a68e4c83330664384814d829a18ac24e8663058632ec32b89b9080e00844734199829a198c161819905b6117407084770cae2664a468bd50c1a4fcc0a78f251ed64f8c7cd445d829a0664070948d08ee183420d906d0032)) (q (ReplayFast.packedGroup 6 0xb4600f9049091a355414382f71eb655dc1a78f8e851b0a34124800105a2409c1ec82ad0fb2175c2d8801f06ae11ec14486f50a2242343da8c4d01523cc40c986c517f9144614487d9003e11ec37a83ff204e0f642d885152a8a244428887b5091a1e1c62688a90d260adc61a4511803e112673082ff01523cd21abc28d04920004168902720fe0d5c1ff87752b290d5e2d8801f211a3b2428a87750cf50a36124800105a2409c1ec82ad0fb2175c2d8801f20921ed43c3828d1c7e0bfc0548f1885ff064c43e933b047d0b4615687d90bae09242d88001003e0a1c16882db0f6a154c82442db8fb21e1c63383d522c60bfc3188cdd05810b4614382ad0fb20924000801f05a20b6c23d84fb0dea154c05487d90bae16c43da83571e62396c7b88193053a047c5fe8c3514922e2a1abc653091a0ffc28a9521089224444908dad0b06064c77142db85a20ab43ec85d70492000400f82db06ae14446c58ec30b621f6400f854520c6159c3ea82ff0ef9159e1438c2a8a8b548446a45118b6212341ff86530a223b147408515032633aa288c0450a2218647984511891a064c14e809f070315bc4224357803e0a1c2d8908d1d9214540228e6123b25474a67883d1eea1da43fb887719e6075c0c3818b22d63ea216dc5b10f6a1f748468ec90a2a19ea168c287055a1f642eb82490b62000400f90490f6a1234146847b09f61bd47ad957717ce05a47c7428d803e410c3ec85d71d621454824848d0f6a16c43ec86531c7e0a348ec94cf106e1fdc4548b1711d22b32124c2ad00023f4a0e3c6f51855063ea9787cf0ebe0f7a01bc5d905a1000600080a9055a063c12483570ace1f6400f851080030d5c12481c708ee16b415687d9003e000414486f512fa0a2451884810b5a1f6c25788f311e223ec468884310f200dc1c083d905b637a43968eea87033c4c43e8e3a806f0a24172817b006e0e02000c3570492071c0c782ad0fb2007c00085118f6a17642d687d90f1d000624085ad1d423a1c2578af9032623cc47d800111a221e4288823f1d59144666883ff050e2c841c082f70c9205b43454357803e0ab40c782490fb20d5c2ec854486af007c15685ad031e071c1ab87b5049211dc3ec86a905121442354c7b5090216b43ec8e7f1d2e064c3548ea907b21e1c39d88e929262fe239dcbff0d8a314a354cb210c920a743548bca8493071c0c785ad055a007c35f824906ad159e00f85668e5b047c0ec42d188ee0b42345ce8d1dda3a521abceb91f960a247238a311eca047c0548f2100ba0cf20e3c18f055a1f6400f85d7038e0d5c2d687d90e5a1eda2a2c5ad0fb21cb434543578b5a1f641ab85450e5b1ed43c745458fb616b4585872d05121cec24085448e5b12042d684af11e647ac3e283ab850e30921abc5ad01221f641d587b518ce1cb43ea92bd11d21f3c8b183d10ebe2fec3a392f706ae11ec14486f4838f0ab40c7801f038e1afc3db47c59db6551475647b781523b4a345c0a91d71071e35f83ab0fb2071c1ff86bf0b5a1a2c39dc439090216b471d8dcf1ce637a41ec847b051214540c9892503ad1a2e24082870a8b10e46e78e7308f613ec19a8dfc875712042d68f211d7241647e581931c8e04cc42388771a8e436c81084fb1ec9063e0c787cb0a89063e124818e838f10e459b418f8d7e071c040818f08ee16b415680910fb2007c7e58d6900d6391c81e80c10072127c7cb83ab2042102c1ec8f65010e047c90c43ab88ee1e945a3816d0d1610320e3c1c70f960eaa1edc90d07b622c21d5c2ad031e071c1d587b508ee12042d682ad0fb2007c39d87b7095e23cc47888fb107223ac43c91b10f8a3c3476f823f030e26043a347c58f6a1f6460882db1f123d546a783cb2b051ede240801f095e23cc41c941f1f720a0c3db473b8f6a11dc2d682ad0fb2007c14385118dea560a1d5c5ad003e1f2c1d54381968e0e0463f43ab89023f2c79087c5095d0d3e2ec956a838f09240e342c7a7960b6a124c6bf0aa5071e35f82ad003e071a0c7c5ad055a1f6400f85d70fc61ed435f8c670f0e1f5495e88e90f9e458c17f8317062a0eac1e88c410dda1bac6328c3317f60b1c1b5873b16860b2c288863507b6063c0c58c5f18c20d3c394824910411cee2d686bf0f6a319c1e88bfb0ebe1cb4042809125ee0d5c39d84fd008a10e40198dd486af1bac36f830702ae4dac69180c7050e0bbc1ab47e3803e154c82847db887238823e5c045090216b456f47c5832621320e3cfcb1e42064c0e38e468f7b10fca6747b78dea30ba3c7c78718ce0f548b194490c610ab605582ac8f0f319c4748c46855b02bc15643358a2a2452156c2ad0f0e3b0a174c2e922960cd468b4787855a181c759475980ba08f2156c7d9055a1d643c3878f200d1eae429821c8f1f3cbc3aa8552842b08548ec4787a0821d6600f875908721e1c84f93bf1bc91e1e21c80450b5a154c35f8cb11bc11d6600f87d9055a1d642a2c01f0fb20ab42d694f320a21afc2a28e2500722b7a3accf1d20b63fe43aad161283d1d263ec87a5164205cc14383f119ee54bc98582268ddf1dd4a6746af8a2a12440ff8653053a4a2a30cd5212585182e98092e88c0f10e46e345a9895e23cc2b7c839289d159e21c8dce8aa7007ca214545895e23cc41c941e8a63017414e94848a0b345c11785050ffe) (q (ReplayFast.packedGroup 6 0x74e3b480af0b5a068676981d31ce638bc28a81a083a7476441e90f9076a42620e5c2bd09ae48dc625406d800211cc03684070c1a1a0c0c5c557082d01b600084730fb2007c37a80370cc60b0c03692a10c1a062c28281ef057e14940d2c9ff27d9062e33182c301471cac9f68d7e80db1f64950860d0cb61a0c9528d7e806f16b43ec801f050e00dc03680a30f6a176416d40a380da00dc00084730fb2007c14386f50b5a028c2ec82d0814701b401b80010fb2007c14385ad0bae2c2c9508649041e4262036c5ad003e1d2400084730fb20a1c37a85d1050e183434183f10fb201b4117403780022cfc0c587d90bae1afc0008473003e0a1c37a85ad034a0f543fb87eb045e31b47f090e922f20d0c5c582c1039600dc0518bfc834b062c3ec85d70002007c23987d9050e1bd40e9860d0d060e5422d81a483a70a1c2d68c1e83171afc00f81c90e92007c7f0800108e61f6400f82870dea062c3fb87eb0ba20fc42d687d9045e01b4636418b8fb216b42e8818a8343010ca67418b87e2000423987d9003e0a1c37a822f09ae312c036c0ab006f43a4aa584f28003000415687d900da11dc0c58289146206847eb8f73006e40ac1ec81d30a5e05ac68191b50f62242c80580a919060b5c2be8bba83a73f5c72e811f003e42447d282c703a63f5c0c481e2858f21cc42181c703c702a479941a1831601b41448001055a1f6400f81a103c60bfc297816b236a1ec40548c83006e40ac2be83d9058e1afc5e942ff83d640ac1ec82c70b720e3447d887903ae10e47068189015237920f5c28914621e945908b47145205ec1b883a52ba1078e000904c838f12449c1418b8002420400081a1003e01b40c587d9055a0d3c81581c703d6427a0e3c3d90b723ad482d838d006623ec02088791ec247bc0eb418b80020ab400f8fdd0b72071c81583d9031607ac76e8fb7008a513c035883d20fa21dc0eb818703123d141c58b4283173ad40c5905a838f007c000806d055a3f7414381c7213e0bfc6c581e305ee32a46ba42ff8d7e120c2dc838d0b5223c47498e85108606245e541e38e1200cc0f142d1850e1e9467984770fb2159433f8cbf0df1071e75a8d6120b60bdc7b08041006501b600082ad0fb2007c0a685d700da11ec14486f50342071c82290891cba0b441f08f7309a6047c17f816920560f643ba891285ff1f645f181a517b20ef45aa42d19cba007c84886cf1f4a09247b984fb20561dd405485491e662444248834a8493480442a911a838f0a240e383e104920b1c35f8c24849353cc82d8e431ec21afc08f84af17c623ec0b48879245e40aa0e3c28908f6092416381c7087239ba0e3c48307fe071c21c8c80858f10e473c4249a9e6416c82a8f930d7e146c58581c798a223cc1c6406d855a1f642eb814d000201b40d081c7208a42247638045289e20fc41e88bd10ee43e4124902b0eea32e4a6784d30a263dcc063819884930a1c14682491ee50a36a2790fb0d6509261438165175d071e0d082ad0fb2175c0a68001003e427c35f81c720560f6462382bd1849071e00f8001055a1f640a685d700da068484f86bf090609240f18001055a1f640a685d700da068400f909f09061afc0e382499d6a4154ae68f6102ca2f8a0d0c2ad00023f72036c2ad0fb2175c0a68001003e01b40d0902b03020f645f18bcf11d206945f3833f07f60f045da869b213d068600f82ad000201b43ec85d7029a0a1c0d090452122422476383ff0d9e011414688e907560924615428d803e4244143828d05b60b1c3fb94ce858f0a1c60f428d8492311c3f094ce84931f74348869923cd068684f81a103d7071c0f1c4391b95071e022803283433ad40c5c0330072390a036c7d9029a3a7c7f48fd71f8e011435f848315bd0006146824900020ab43ec801f05a20bfc81383d900da11243da80a908ee007c14486f5031605ac8da87b119060d445eb418b803e1d440df81a080db092400082ad051a0b4417f902707b211dc2d887d9003e0d5c3da806d0102362c0c581c7058e078c6e2849f031e07aa163c045011a20f443b81d703b2061c4c08b751ed2047c72541c7851a0ab40008249038e0b420f5c40b1d12047c2ec8c4d113a2e2a0c5c01f05fe409c1ab8d8b07b216c40e38283031607ac7478ea5234247fcad441eb808a0e9c046418b830e062c5ba8f98838f0bfc00f902706ae1ed423b85b10fb2218400f81c680db0004124828d05a20ab4430806c834311dc37a8bf480db007c17f902706ae1ed41ec85b10fb2154c141851100da3a045008ea480db12341ff806d008a0b1c0468cdf1e0e20fc41b883b03fe194c43f882703d6214413b8a0b11520a641a4851d1a9e3b8c09382d70bf617cc208821301ba1b6c44581a08a231d440df851111d22fda2a9c01f05fe409c1ab87b508ee16c43ec81c68a231d440df8bfc86af0f642d88ec91cc2513c41e887703ae07640c3818b023e3ea44c08f7485ff1f6401b87d9003e16c417f87b50bb211dc3ec82870dea1e946798b4705b61594636871d0fde135c6848c6a85ff2d1c2f682870f4a33cc00f8d911d920bdc0228f750bb21e9423b801f2ad615947d484cb273a484c20942d18fb20ab42ec800104921f6415685b1051a007c82487b505a2409c1ec847705fe02046c59033093e063c62682bd038d0bfe78c82ff1c7d) (ReplayFast.packedGroup 6 0x4546f88e311c7a391c8d88073003e0aa441e90bd1c8a43e40c394dd0c1219fa08ac10500d6476441e887720a20aa481a85b51686061c1e881d4820b041412282a9094e476441b90cf11d6045424085a7055a523208ac0bf055202ac5a18f4d03563f1a082c0ab1f95032e06584a7027604540e480b7094e04ec0658115020a04c475c824d26e23ada098c06b1d5e127c039811503920b8402982a910ce0f040b28356820b129c09d80cb022a041412684a726e252b2082c1150b6a01ac1708053026238f47238073055242f40c3808b106e20f4867887721f2075408b8e231c064fec0829466826304542da827f23b220fc41e8839104e21dc479826b26e2269c0fe802502620aa485e951526f104c682e93ad04be19ca08ac27f0a7604540988e96822b04541208efb04a63f2c5f593711f91094e77d84851c2e00e4253801f1f92193c2fd8960848309fc29d81319a0e0fc4ab2875b0262090413f8252826301ac29d84a7026250e2129c26b26e2184c8db87a68263014c0418b09018e388c1aa83991a7604c208ac115048b02ac70b411585c209fc01c811501564dc447c8fc90bda46b208ac039094e02ac7e5801f05523f24046883911e6097c7e6810d87e6227a065ceb30ba2129c09d8245019637c401c85f3006609347b386191ec5032e24181c9094e0104ae680330d7a02dc09d80cb1c8a186472440cba36220f443b85b500d6129c86d81870196177ca5640cb876a52ac81a8cd5294e2d0c12980cf054a032c65692f70c52043408a82e30ab5091612284a72a69091603583b504e209147ac8f6500e6098c15490bd08ba492c0d7823907de4de2122c2710a760724035827f094e0104828801f094a0aa43188e3d04c62d0c19d81b507de0b7472182452ae518c68d8883911e620f443b883b106a01042da806b21b6047c0c38b43014e40ec02d825f00fa571c81f45df8d5618c2138c53b039216d4035827f02fe09c47b28df11e9203044338f6084e346c441b883b107a433c42890f90bbe1294154867f030e09c233fd1b1107a21dc0e190db1c0509c60208b43014e3e3402d80bd2372270c5d382711045177e0208e471f2e047c05e94611a8603643b485de8ba317447594673852a46dc82f466f81563f0a30ec61d0cde3d8c5f58ede8cdf46c4326c83710864aec78d461d9bb62fac72245d18ba23f0a2fdc2951129174605585d1094e17ec7b18edf1be2193c44a84850072377a2fdd1b1106e210c41f8827094e225414a88a71bb6391494394848ba317442fd861d02be18c613f92f70c1e09ac9fa45fb894e007c7238fcb1eca0fc48d880ab106e3c8442182fb052a227a2e8c5d10bf6187670b91d9107223cc3448fcd0c331e6c97b45fb8ca6120c13f80ab0be646c441b88430bf6146c45486ab138517ee70192bb1ddd17ce76f83791be1175e3b283de8ba3129c2d4c01f20a10e961d2916a8afb14d48a7456f82e614a48cc85c30942474c3c8456d8ce619bc2f6844723e210722b3d3b72585154e0358ebe8a4b146ca31944e883f120420f451da9aa2562288c7ad0af61e9a279c06b1e49135e0359034898f4f444c9445b890a4cb2224c629131510c6035906a885f01ac838441f890a55021ddce390115019e24785ab0a2a537403389110c964832033c1930a2a5374488891b108623ac90688792662545c04f85830c9a075c033943b07764782203c48111d90fee397842e87eb14542d381f287d71dec3c943d1823e3d721e0c4a500e618ac5a1843108a60f4489543b5995235421d5c96f24f5037e12b80de874f13f404d43a5910a27e4711438b85aa0faa1b8cf970d9240821abc62b044e10c21a8c4c5098e05621a7ca651f450d2e24782e8860f01ac83742ff8b5e3f7a174c0390e890b6e36e86e885a301ac75e42cfa36637d2163c5a7059d0ae69aa8702855b529c9058b42845f169c7324227942e42c407a41f3a9f649320f8c5150b5650ba0f7c88f03fe1d0c463945083c700e4a6741d3a3ba39620e5d209191506962388c2105ce0fd49e8852c834318ac24e92b52521062e966904c81471ebc886861d083d01b62968d7f093e42e201bd08b298635fa016c5ad00021f6400f803700da183415685d90146319c3da81a103164fcc3cf8c2505060af4178802d045d0686113868281471f64000806d0bb2007c15680370b5a028c35f85ad0316078c61387d9261600b20c5c18b0a0a0af4613418b8fb2459c3b4860d0b5a198c16184730e564c2c387930125fe32b414481a08147007c3ec8001055a183434185d9039501b62d686630586000423987d9003e01b43da86bf0c1a0ab463380a30316101a051c01f0fb20004156860d08e62f5434184610ba206940518bd480db000401b87d9003e0ab403681ef03a607cc20341d38cf20a0c2d682bd045e452c01681d283df01b400f87d900020ab40f785ad0cc60b0c11381f1080d089e15e86f883df000401b85ad0cc60b0c3ec801f00da07bc15681e303e207ce2ab8d7e83e318342398bd508c207c40d2c227057206940f941f188c211cc39593ed03e215b20f1d3f30506072c17481e3005b1e343ec845b261a45e4183834306be302c306802d1c7635fc2b18bc4805b01ec016949683df01b400087d9003e0ab42e881ee855b54bc8b18bd483df0a0c2d681cb0cf2074a0f1c2bd0a09)))) (q (q (ReplayFast.packedGroup 6 0x1f2485792610c8509c6065810504e23cf409d827d1d050ae69a282b884fb00e4035831b04fa3c9218dc5b30ee21ef4231430d820a34fa180c62b0c2a09ac32141b983724932162c77b2b321de46a9427d99ce4d1479f4105815e041413e82c50b6a09c42429383108a28848f5858885db1b2c30d945284fb041409d827d171e3f845c781e5059509f679e827d086e3c9213ec13b03c9041609d8105094e09f421b907105c7007c83742c59fc2129c00f8fde84fb01440f28723214509c679e84a7003e3cea0f2c93f0c02288423a807f2522068428481e0820b04147c085b50cea3e040f2806b1f36047c068853b1dea01749c9893f14421c747d98faf09de140c94841e5843e1cd47a541c78a6a1672082c13b0d1e04143bd864f038e24fc51085ed099619c449c90f918623f8c7f08d252689071e2da8674820b1d3c33a40cb9c82032c0578104824b146c32995a9104e29644554105819602a4082412389061af419741059f8604ec065812303ca0414138827d0b6a120c162805d1f22071c28d818913b24d3c42286d903ae0c6c0ea86bf002247ac09293d727f6152447f86510e0a0dac36b42c589063c7c7778f031e1a146ca8d89110a921da497b410583ca09f42da8483050a041427d81751e3e3e5402e81c70a36062442286d903ae0c6c8f583d52a5904160f2828504fa16d42418f1b00ba0b147b18f4908f6071c28d8105269d0b1602e8483134a3e4213ec5b529da23cc13e919311e2210c35e8a570a623c3213ec5b5050a53b447888430d7a14c4777851b069d079605481e504e31d6478d41e59f860794138827d02c63fd40d5904e84fb09c4171827d0d7e16d4298884710ee1f046958ffb1ffe0a2423d8c3b236a53fc7a986e30de2436c0c382ec84fb120ca9288f1108614c478d41e58d1a09c4180820b058a1afc0f28169050a01ac32981ff0a620a74422888f04fa0d24186903b1aa240fc23d91b50f4253fa186c169050a413c8da815908ae14e429b9413191e45b20f2c169050a3c7c7918c3b0f3651041f983a9224a0794aa587f8858b0c3477d8531108623c4162430d82d20a14241952511f621e4478884311e616d42988f1f08f630ec8da8edf21b6061c0aa851313d23142180c2711fea05a43e042e39e3e4c5c7814271815209c2162c48305890b760c390da84e309c435e848305ba3bec1978f0c84e30a140b482710eb21af42418efb2a4a23cc1d19193111e3c8c9e1958707e6549a138c27105bb017414e86bd0906521442188f1058b54947e1427182d20a1403586bd09061a3403f8f031df63c5c0278d630b6a549422788f311f6464c427887904d609c476f80c7154e22141cc85ed055e502c8db8f2284e3436c0c3815501720e2c34242638a2a4832091c0cb015e048c8288fc3019602a478d806b027640d42428d5b0c9e1a5412fd34520a506e61a6945c824703ec828410580220c8a07dc4a7003e413a069d58715860dac8b740cb9d66032c09d80d301f638c4712941f107e209c0828e47024649f46ed4123820a391ca0f883911e620dc475883f104e56742418c9100d61a2471e8e490156385c2da8cd5294e18bc1568b431c8606e42cd936f0b1a48c2082d41f107a43e441f88270086129c00f8e450ef60c3472181231bb60c840358e491c7a44d414a862b217d03ee06580fb020a097c326941e84bf0de47814245807207fcac3836d06d61bcc10940fb8196129c09d82450b523fd4828904f00d6507c41b8839108623cc81a825f1e3603ec17d4245a0a2129c4b3948c81a7034c720412380d6259c71e40d3819604140698ff521963c6a069c105094e54d406940fb852a048a069c06b206a041406584a70276091400f82871ace35947908ffd1f960fc402e848506ce129c06981ff149e476418083af106e20ec14a8297108620d4160809b04ae086c19680fa848b413c7fa91d9107223cc41f882704be44d414a90510247414c1799344820b032c253866f291a00e42da810500663fd4072d1d9107a21dc41f882710fe00e432981ff2526561c14a8b43030e075c86d81d500f6466c0728212820b41444b384d68197032c09d81051d66048c72042058c961af48e24123894e0814a9a82050246090632691d88247081401c84a70482007c65692f71f96408416a87691956048c388424180d6414481a862b203a413c8ec883911e620dc4218f1b19960902102c05300d614ec2538081076a19bc0e485b523b220f487c82450d1a093413594ab050632b430792f720460b7c9118d3d040a190c3b492c90c6a1534a5384cb14720b1419d924b054a0d82122c66f23b220f487c883f117a00e402984a7048a007c65692f720420b543b48375024621c41a48f972b62416a122d1d9107a43e429d84a708fa52342da896700e6408482e94dd06e2416c19995b10bd24482082ceb30196129c0829535048a06ac30e425380721af4a78821e848b129c1228e171be238c47238ddb0082007c2428e4506120c841fa87891c05091603584a723b220e4479824520360b2c81e8f17003e121481d830904be0fd47c6903f146a40e2122c4a70b52476441c88f3106e210c828862b1e360bec14a901d209e090612f9053217e0fd482641058196041433784a7026206ae1359023129632b2098c24d2959045615989c2820b01ac25381050b6a) (q (ReplayFast.packedGroup 6 0x13a49258422820b04140af821f015e31cc0d38eff0d7a120ca9288f323d616d477a94d927f5087e082815f034e120c05786bd1dfe16d4a9288f323d6464c1878f10834f4c6c79d415f820a11d403f80bf0d1a04ec0d386bd127e288430886010996057c0578c730e6a18f4331853b027e13bc10f86610982232210fcfdd171e3eba0afc1a7015e2884265893f0bda14ec1298245043e1af4241815e848b24fc3008a210cc611d4346824504e34e5489042538d7a192c29d859929da23cc8c9866b0ef618f48154245927e17b4028847502c6031c04982bb260e53d42cc87850936164210fc6bd0a763e0428d919d1a35084ea76921f2b31069e98d84750fe21d6480a4105894e02dc08281a704a63a0c35e821306522fb2109c8450a6107de27080c8834f069c741805d1da2496c10941a7820a02fc09d821f0a763cec6bf908b24b6132c16d8f090906476441c88f30d123cfc7888ee5024a2fcc77a8f39034e07da10fc03909063c52082c105017e04ec210853b0026060c741821780ba084e11e8ea680271af43258483007202348df83a3107e20dc41c87770ed646ac4a0882711e61c9450484af29ee206c0098405080609dc50588bf11ca0a644bb8933076e18943524105817e04ec29d8183020a04a62398d7f0e46422c306828705b6005c95c91732a8d041679d80dfa196405205fc0df1a1602fc0548ebc817f04142538085049a02fa082c0ab0596476441e90f9107e209c43f874f00d604148378bed08e6183492d8417200209143eb4105807200cc035906f2b8641ca06fc0df025201ac79286bd09060414165815faa4a23c442185308253037c0358beb1e49037e06f830726360b42082c06b015e3af206fd1d900d620dc42192bb1e4900de06580df020a04a43db80ab006e00e409d8fe123b207ec41e90f90b6a14ec0af8183132e16ec5f6415fa3b220f487c8877107e209c01c831b0b6a405c0af8f7d21b6061c9718b4282bf015466a862f294e16d4654909f214e141c1f6815f058a2fb20afd4a70a06141c02a8cd50c5218bc65494fd0f2e131c7d9858b02be4fea0fdc8370b6a14ec25385710902145420381531956174c33282b314b622a20afc817099618dc20e40378f6e057c29d94a72146427c6bf908b0c1a140c6a480370c8e065615d868282bf15c40af90a282df06d4ad894fd26ee2d0a094c42f020b037c4b380df020a02a4168411d8ee21b043c941058196037c05582cb00d61d3c09482a9027600e48ec883d063643e4082811d02de41b47cd88670d922fb20b7c2a9094a41b483981b50a6a254c3e18615014e168c228806f22fe520a08ed1d905521d3c01c883d21f20c6c035811d20da3e6c83986c927f651844a990bf0f86087c265876908a20fcc4708816823b476441f8827094a41b480081b50a6a343a082d1d9007220f443b90f9106e23ac18d806b094a120428a80c12556101c65584cb0eee1dac33282f3115210142018105030e029c01180170832107422784510d6e1ecc2bf84f70e5224bc08e89071a0a247208ec15b0ec21322082c515090201ac86d81d503ae04142c184db023a0ecc36988fc8253259c09441538b4e120441b88eb055904a603584a705c5041624085a713d9037e0658105061a09c40a98da31da6037c09480390a7604ec30a826b085e27fc0c1832102de06540d381f7214d0656242902f06123eca0c1c7f108a2180c30a826b13fe265c225827f2b4a23e4911813f08561c84916416fa13e0fd481741298072037c035805d090a072429d813b202e41c46d38da9283e20fc41b883b107a0c848d58843106a214487c90a7215a026c1fc81870252171c0b780d103ee3ecc0ca80bd0426085c222818305ae48ac0fd4217a14e01ac8388da903ee3ecc28d901724820d2405e80d10b8e126c1fc941f1076214441f91ab007214ec25691190ed2150c40c881d01b61f1c39f876d00f64ce41d0842b0576352460642138a36507c41e90f9107e21fc41b94f928c219a433288a900262b34547821683ef171c24d853528b2297c2d085070a0642bc3df92610c8e1124321416f80720c8485385c7030e369c02e8f7d00aa1dbc7d98195022e05bc817877b0d9212b42b64117839207ec08b807d151e2f4c2568bce8253121402e941f106e210c04d90ad077200e419090a707f2369c0e4853b213e12ec28a819b03fe0a5c9db812900f62a3c56681f71335037e76980df24b6428a06fd0a308e600e429d813b085e36a480b815f0e4635fc845860d0936005c2658f7d085646c42818d49107e20ecaa3864710fe214406f902e82bf427c6bf908b09962fcc7be402d894e40c4016902a82a7129c09d801f02a609f41834129a3b220ec41a883f10fe00e403e8213064e0c0c416812905ea2fca0a9c301064600e4035805d090a0c3409d827d065e476441f8837104e210c856809b052a061c8008d710fe641b40fc83f51f3640940af81ff28a20d241bd8153089e1e1400d841a84fb09f415c4301894e007c035832d060241ba196c30d064600e402e810506020cbc196803900d61214253864f12c20a5444a906d07ea2fb2197c03900d60c84839432d890a193c0468961106e0a5442193410fe50c8e082832302760b4415cc49d191e0ae2191c06b020a04ec75e827d89424a443158c8f0a0e140c9aa86b11372) (ReplayFast.packedGroup 6 0x129c09484710f3a0fcc5138ed1236614b4173811d02363dec01592971fbd04a61438b2108b206e463f8173016d045e0949096803b081416f801d005a46cc01c841f1b36367c8518f3b213a3dec0af86bf00ba091c8ec932d214a3f7c41b883b030e066c1fc85cd02c2210c41a811705f500b66bf860d0396138c26e878d044e0bd200eced108e2422c3918d7f0c1a1fc40e5801d09c613742ab85630f1a1e640a782f1005a444c17a82e30306182a17ad2b9191e18e216fc41f05be08aa171c2bd17890b7e23987f104533cdc1149098840b107c102822b08e23b443f891d9107e209c80a90a324fa3cea115d0ab1db23d0401c8f14840b08ac10242a18b4a1e6430692d120ae4fb44e8422b9afe18340e584e309ba1e342b18bb1044f0aec4ff926d0c8508161028473044e1fc479b84bb0453432c80842278072107c56f42059d9a129c05b82050e4635fc30684eb0396007427184dd03061e3430542059afe072c2b1855717c5072e3068d7f17aa068c0dccc8f27d9060e66685ad19a505be27e85bc82bf3ec479d8f7b27c6427208ec2ff2139045626586ca8197146c0dc40c5a91e480c27481cb24dd004e50b850b0a6e0552003c013000e00da05fd51b1c19019e08e8066805f210c017403780d63932003c013019600dc05480cb002600dc4b380cb002600dc09d80ab018a001c735829f094e04540af851b017e39a2003c227000d057e7c0824d1c1d04566e6824d1b79001e05580071cd604547348dc7053e47dc2418e0902be0104102415f9bde546c93d40078156001c14f849f195202040af8dcf1c2238ec28d81f31cfa2c7430b415f893e32a404084a7090608ac0af824d05c5057e707851b05e9001e055800702be373c7088e211cf220bc6fe415f9902045424182f51b8e496c0c18e2b2056049470640079cd6129c84580070906320417a40c58276032c0098037018a00dc09d8e6b0156089c2538e6901d7093470c40c59cd602ac24f853b018a045407581b5168615f415293c701c5045625386bd049a38546de953b1bd503ae055853b018a06140758e771bf63734020808728ae04540a940eb815614ec06281850a7608845a182b301d5031605580731952020429d84a700aa031c114815f165206d4ad8891702de2d0c180897525b617a4375835b07220a8415b8d0122424ee428385db04a2205c16f8d35068a1054062415f8156129c0af80078d7a093470a8dbd1c3a53c400383ce82bf02ac1b280730452422c6e68e770a2a50bc265899702bd0c06239849f19522d0c15282b301c60d849c88d2285eb40b47078653069a296484742e39c2a0c247c042c5894e09de00f8e68806f04ec01b827d1cd509c6253801f1cd500de01b8271015e31cc98d82771c3237844ec8e0884e300dc23a8483263609c4057829f05c61af48168e0f0fe20b12171c2e31c6a12bc47991eb23260c3a171cde71c3e276470742b99cd22fb41848e0884e300dc98d82b90a7611d424d85350b3a1a3449f8a210c0209c2162c1251c590ae615c8dd91bca379c35e83ea857302bc2418a2109960ae435e8e1f271e39da15cc3650a7612bc47991eb057238541a38990857318f42a6877b1ced00be0c9802f04c500de09d80371b8d0ab6aa58250853f16d470c4037806e14ec0948e6905332fac6f042778d7a39a2129ce2d048b194c41442358b4e399a102cd7f09965312082c189038500de01b81051b8e120c6fa91b1106e3824a8d8e34820b00dc6e381051cd211cc10291210c92120c6fa8041270a3782102c473030637e48d887f1107e38ac413927d1bc9060e2d38515163a35fa082c2051c6902fe35e84831f46001c56f4037a902371c1028beb1bb100be4b88bc68027032c01b81050152032c01b8105017e04ec009802e81cb1d8c2eb4013894e02fc08280ab0842004c08280bf0276060c2da813b017e04140c1853b025203920c1c0ab0a7604a47ef40e59da200e4019818301c908ae23985590c2e13843024013849a004c74e40e581ca4052113c53b0251057e1278cd482172eb433c8572805f00bc253824d01562fb41028e9c805f14ec017815f0216061c1108ed11ef6070c7d84221a94e044c66a862f195235fc0d384bf04de4dbc285421f823e4a5a085c15f015604dc29d8185093e01cc6548081168656dc15282b70566443ca5380cf034e40b40858bad0a0e252c9568221066d069e6bf860d1a92191a0afc0ab026e14ec0c2849f294e057c0da81b30b2e285c085847307c9057e66a862f294e127c0398ca9094e2d0c15b82b301d6042ca22850712ea4b6c1158d01244e176a085c4a70b32174c08d8b5481d71c8c306801b070d038e1af8763046900be05580731952020429d805501d606043918cd5294e40b4317810b0a0e140c0af91770376165c2c6859b26de42bc0178035034e038c10f82930c2a09ca10fcbad053e0fdc3d641a788321074228863724c21d9c4d687ac805f141c02a802f049e185416f80ed14724ab20afd02d19aa120c5a182a5056e0acc4ed910f175a0b7c7d881252029042e66a8629294e129c2cc85d30bca44041359111174601ec5aa40ef81de0ce48d4810a81d702ac039822902be3354a53862f049e265c30a84e101d623e4594850b06160acc19d415f80e608a402a8ca9122e3354a53862f049e179c880822705be))) (q (ReplayFast.packedGroup 6 0x242200ac01d002a06e403584a7003e001c09d80ab00ee41bc154810f01820b2c154806b0862072c08c818720da045c7b541198a5e11c403590bd0046005c0aa8d7106621062060c2cb00d641b40608f9a821f01ac08781b5023241aa087c10f087e02042188119030e01ac8ec883f106e35c47cd8827219e36dc8c2949502963dac81280b900aa05e407741198a5211c404084a5217a475400b8118821f1294040806b021e06d429a90bd23aa005c8358471023336dc20c410f8596020403584311ae2215c08780172939043e03591d9107e20dc41c8f9b104e433c4798d4d1066409442f907280ef00744b38015802a01ac253801d003e413c81a8077000e00740dc8015209618ac78d8039094e121402e864f011a258441b8839052a210c4798133021e061c3a3898103163f0c1238f5c821f121485f8fc31066414a03bc01500d640d400a8f1b000e00740dc80152096129c00f813b209e01dc01c91d9106e210c17d829505e64134406825e80ef00e40879251143618ac29485c3093a474c0d6838f090a0bec0998295030e441c03b92550cbe140c8e4410f8a52170c24e91d3035a18ac1c790af090a129c00f91d9106e210c17d8133052a061c8e7910724aa1974281856f0a3e0a4ca984015837201ac00e80070306005416584311e4a4764253801f00d641bc24288371072210c479887d026620cc8368187119a41ca00ac01d030601ac792801d000e06e40c1843100d6129c00f813b20de01ac02e84850072476441f8837104e210c0998187236624a47b59001002a41b4a4c88131f3500560358d71090a128429485c302324954839810f0d8241d432791bf1f361da400a8985230106e600e81b91d65072e27284710a5e059c63d932483730b440c1c13b04f905ce8858eaa803b001c09d801d02e6135c8288eb3209602ac0c1806b076a06e47e181cb050e2d1c2c082f70bfe07b602c85e48397129c0008477093e00e4040904d20a657043cc8f9125ee14bc20583df00b219642f241b988ee127c039806b076a00e4040852907be06945a38fc30066414c3cc8d5f22ea57142738bee834b127c040840d0a06529a0c1c0ab209e129c1268fc282e7007482882411d6500ae86c95a8803b001c00e802b08620b4405582cb02e64f7c0c1419b80d63daa0c1c06b23b220ec41c885111e641c43068b3f27e601ac1c690011ed64094839811f043a1b4496884cb030505ce165842f00d6129c126906e81bf476408f87aa80570074003813b0056037c0b941838cee525a0bed4a70a52140c2c684090f3e15920b9c4711952127c0408929236614b40368cd5294e50dc31481730cc21bb436f83fd0ec6142c185811305de2d0c15b82b3074230548164173893e0204654852d286e3354314862f294e01b405584710a0e19841fe8ed102c2428c01c8fdf006642920b0c5c107da1c5206fc0df0055045e2d7821e81bf04ec06f8cd50c52127c0408ca90a5a50dca5391b31252198c23886610dda1b7c1fe87630a160c2c08982ef16860adc15983a1046d037e09d86630156127c0408ca90a5a50dc3248cd50c5218bc31094a7236624a423885710a0e140c33083fd0eba037c01c811723b220fc41d882710a23f8480b8f7d023e44d414a8b430b1a52cc34f8564822f00e42538483049a1af48df91d9107e20e44a088f30d4a53b42d287df1a02336c7f1817d07e6131a06fced3094e093474e402b827600ac06f40e790fe086206fd097093e01cc84594a7034e0884adb402ba132129c12691ca803b001c00e802b09e601ac06f907100d6039c9ef906e81cf01ac865900081bf01ac08b806b00ba3b0411e89291d4500ae2a986d5007201ac83c8f151e4d007600e8007027600ac06f8f370a52126c64781291e75037e003801d005604ec07380df093614a464781292145037e294849b1252323c09480de81cf00ac114848500ae1c8c115402b81ce00ac79b89291e7a129c05b84710b861af432580391e12507c8df883f0ed2209c8cc89f502e63bd4ad48f108057039c09d802b094e02dc5f585290936170c8e9847100ba121433191d9106e210c04d818723ca167c281810707be1d749308661083618a4a12402b8056039a0afc7bf1031039e0738e82825311c43918d7f00324fb41ef40e782523b3200ec0070276007416880e709e601ac08bcbeb20e1039e0358f2508620b4408b805d0072039c165819308b5045e035907b20fa4f7c865900281cf01ac21880e720e210c408b830727be1afc02e806b09d608f48024117883e25ec25740e78b5a41bc1509072803b001c09d801d02be045c0b08f391e7a060c01c841f0d7a039c77f41839e7a107c35e819b1252060c7848f3f283e16b4a2a419b8d7a192c01c91b31e223b9449488a31e1246fc79f82d70ed217341fc81ed1032452c95e8369187105860af811702c22fac84f416182c22fac02e91b31efa091c7f0416182762fac0b0819b0d82060c853419b97d600e40c1880b214d058620f81610d8224a48d990a70b9a0fe460d82f1095a154480b8f7d07560b5caa98fb282c3017401c84711b520eac2968cb11f664cb42d281612822540c2bb84dd0a162f7a0c1c5cd0349057e08b8e8302533b4c4948216822f3b3479b802b97d6426200ec205003a00ac08b411d8e620fea015c4a7025200acab890a28057) (q (ReplayFast.packedGroup 6 0x49f411e82d71122002490b4149866a3792092cdd11bf21abc6f640d3800e129ca1e84a7000e510c01680bf08f6001c08b813b05120f842a8840f1bea134c069849b191e03a62768e6d299653fa069c689243e30c205fc1171cca00b41028117000e129c09d806b017e007c0698e1901d232346ec8e33205a193c2428695181d03a670c8dc70b6a129c00f944f107a43e4734877b05f2354a069c06b0552034c6e08e33289e01cc0a986fb2055034e06986070b6a0aa420784a7003e11f4035944f107e20f48d590f9024a03a41fa89671ca10496253801f00d606d41f18b430c92394c3bd82f90ce1034e154822f045102fe05f8007022e03060e58dc6817f081408b84a7018202fc70a8e3b049a40b205fc007094e045c1028e19017e093473440c197da01ac0168205022e001c1ff813b1c3216d406081251b9e370c6e586532b2a5484538876910e6209c06992f71b7d049608b8e6b000e513c41b84a72a424b32060c1b50afa25d46e384a7287a128c0da85350b4647545a185030182335415b82210bfe18dc1e640318062379a05fc5b51b9e39f4a27877b107a354c87c82f8805b081408b802d017e382c71b834d1c36129c0548de3090a062407d8e73003e39c4087800b00120c4a07dc653053a2f2c4228865111e56840a440bf805a045c102800707fe129c05480bf003e03ec5e885511c1216d406540fb9baa38547c08e1f090a44ba05fc1171c12001c08b8205044e001c08b8205005a02a42a883ff017e129ca2182890a3616d41ff848307ba546c0928653001224449eb8549108a1da449e86830c1e375a05fcdd51c4238547c084850a360a74329928901f500b608b8205000e129c01680b7017e38dc70d8e0b1b92230c73740bf817e129c00f8c8103e603a205fc22b017e0ffc7068dbb078a384205fc3ff017e37046e58dcf2aea0d3432992b2817f513c41b90cf017e38ec8d08e78817f120c4ca80bf205500b610284a7016e045c0038197043e0074016421f800e045c0cb84a7003e03a408b84a7003e087c2a8422f803a0b2a0cbc4a300d608bc71b8e0b1b92393c7398045289e01cc1a68a03032e20dc007829527ed08be25394430906181c0fac1f51c1108ae6de8e211c2a1d347c040318d7a00c473b41f380d60d944b38e3303e6370a074c96701d108a66de82cb1c3a054ca274227881e0ffc25394431c12129c70c94ad04ea3992110c045094e00cca214001881e000473642178a42085a102c0af0409087e15c84ab095247a2102c007040a103c25394ad1556181a102c0af0409085e1a68653070508160038117015607de30384a7003e072e73593bf1bc106e61e18818835b1284281862b248d06863e186b0833711dc3cc95c517de45d20b0c34d2a91052e3b993108197193c06541178872001a07dc6530a360d34ad083dc818707fc95b944e818301cc0da8b290afa2d0c96d8682802b11c44739291002e008439884191b6e0682003c007002a390203bc1a5168d001e00a8007006d01b66e18beb1bb900b60358e4e805700aca0f4007827609f40168007002a399403680771cd23294061407780da0a040548e6b00a24354172864b0aa23784704829d069a13d413c406d94a639a40548e6b1bc213d4060402d827609f409d8007002a399401680771bc232a4040806c80ef39a42f88de11cd6129c075402d827600540038e6500ee00b2019ce19006639b2016ce6b090a00b46e340c1a4fa38a2016c929005a094a03bc0151b8e2fac735404f845e39ba00ac007002a013c26b807700d602a4792407781f610c405782cb00a20b940358475026e01dc0b58d030182066c08f90012952409207dd1b30861013e027818301f60054027818301523c6c253813b002a013c0038183209602bc08b811b82d6127494888e7191e4d140118a7b12621ec208bc11702330b9400b88e6822f3e4402e84851f86043c80e40c58a1207dc062410f83120e6c49e404f802a02a402740c185e2138c38f404f802a001c02780c1094e01aca1c40c1886203040358f2500d6043c291906e821f02bc16591b300ed03060358f2500d641c405782cb0d7a46cc09b807702d6066c08f8b5880ef066c03581451f35013e00a800700ee412c0878f1b090a02bc7e183d10182013c1408a2921aa3d7480e8f91007606249c180bd108a211c427886510ee03649328148821f11e40bb8d031e36030602e9051047a3fd203bc0770182043c5298f3a821f02bc08791b3026e014417280af14a6477c1ae902d02360bc47bd9015028a0b5c3838fb0821f02bc16c40c1a636425a03bc0c1021e014417280af23be0d748d982f1026e01dc08b805105ca154408c90171efa05ac08f94a8822f24fc2f6835d00a20b948ef82f10c961af408b8d591e71045e35e805d15f240ac7bc9013028a1c3203bc0af00ed043e060810f21323cdc59294ed11e2210c43e9094821f02bc7ed40c18276126c028807f127e288464785ed021e072408b82e522e214a426e943724c21d5c3b1875d0182046424181c90936463c98389350b4a16e442194b723ca141c0c381bd02660c540b08f3e82333ecc7be81451e79045e8ef90991e6e1d64808410f815e477c03b40c1944211d40b58d9919b645d4a008d890046528203bcfe11dfe1d647de4015802a01ac03b9034803b0aa45a18073094a) (ReplayFast.packedGroup 6 0x1ae496640318066129ca1e8117040a3864250809100ee00c4033403789420682017c117005e00da019c117006639aa033c067015202fa033c00100cb129ca1e403380da00b40338033145205ec03282852922006c3d88187022e378408b812f1c51019609180d3018200b40338285006628c408b80651c11034e253943d00ce045c01980eb0a52030401682852922005c0bd847900ee1af409d807f023a126c704842b085a0f7c0c485030c52147c2c68b9a8067045c73280c100ce00b4019816900ee1af43258205022e120c1ff8e190b6a54947d188f311e2144c4478843053a2f2ca428187001645540ab40c180da02fe08b8de08067081408b868d0066089a03bc033022e39a2036c0a900cd01ae16383651cdd019e0358117040a00cc25380011ca60b2c126806c806700cc08b80368067019c0008033005a4394148817b0036005c03b88812ad61ec46c480b78f4a27342154077800200cc0f5802c806701dc000802d09f60a14241847b022e103c25380330316399419a8df480ef126c000802d09f60a14102848308f6045c33182c3081e13b403b8c8f1cca37d426989150a3638240b480e90d7e2f6a03bc29f1cc9019e08b8270803b3a2c2698ecc800308140168117000e04ec00e802f1b8e000403380e3017d019e000840f094e52b44b380668003129c05b8ca91c32529c23b8287094e007c000944301a653fc25f8880809f10345a3402f822e371c09d8007022e00b4102801d009e01dc071802e80ef001c08b802d040a007402780771cca001c022801d040a045c207944f094e52b40fd8e6680ef0ffc70d8e1f1c3a0d9428a8fa319aa18ac710404f894e02dc25385d3094e000466a83f30f3649fca20401d840a00b408b80070276013c03b80c1003a371c071c40f094e0114a568e19194a37849a28e6d0b72098200ec077003a030606080bf1b8d03067348067894e019a03bc1f7195201da027c49b040a00b408b8007081e129c09d804f0c0e52b46478e191cca01142da8087063620e473688f3268a53b4a21404f8936129c00f82870c0e510c6478e191cca011424185b5010e0884146883b288237d446985ed0826132c064916d0af607d2019c235009d00be20783ff094e52b4a21818b1cca192c35e820e805b00b408b800700d600bc019847902d6340c07d8e331c4e02940718df31ca617e406040fb805a00cc0178205027603ec253811a81f700b4019802f022e001c054847902d6340c07180fa8183030417e887f0ed2235c94d8fea81f739a471484a70bf2510c6048de081c711e40b5852f051246d40aa93ab28020f244e680e28067001c2538033287903062fc8b90806700cc1028117000e04ec6e389671c32513c41c8de111e6121424e8c8f094e09dc41988b2806701ac08b8e4d000e045c102802d005e03ec70c80330182129ca21840f094e04c2019c0c11b8e129ca218477093e102c297808307be1964384840f00661e6497b81ec81f700bc0168205022e001c09d80fb0181040e29781670b2503ee70c84a7029201cc37d82a5036a2ca4654849b08ee448407181a5281e0772017c205022e001c01780fb029638d470480a902fa040c24282c5069a193c0a94103894e007c1ff8de71bca1204081417d894e007c1ff8dd51c3a387c2428102829703ec09d8117040a00b40178e3500fe11e41f38649094e007c054806b02fa3e047028dd31c1e04942428e1310661b040a5417d815205f470c4197869a054a0bec07f08f20f9c3248de1069a12140a9c1890e02211449e800b001255ec13d41258a52128418c85c104ca23343e185070a0606f48d181b880cb37d47338c9f1946019207dc117040a00bc7048e35015238641a68de1031203ec735402f805e081408b80070aa2371c704944f107e20dc70c86a11bc102fe20784a7295a0a64735402f80d6045c00383ff094e00bc00f80bf12ce38147288e3317d2040c72940bf894e0074a1e402f80d600b41028117000e04ec05f802f024639342538125029339a41269442824b01cc6548709017e06940cd8dc7006639aa091c11701d7081470c40bf817e03ac7008dc11c76265481540eb81a6373c70888c31cf1034e6e38e67132a382205fce211c2a3e0470e8483042d00be035802d040a045c003813b1c9a129c0178e6900cf03aca21402f9952128c294808108ee0f7c0d2865909ce032431c817d16e900b608b8e65017e081408b8007027600b405480d306ca04941628bed094e01ac0918485005e512c6498c9700cd00be24e802e824737942408122824b0d94253801f1baa385470f8e1d090a048e28a877b07fe193c9db93f9126a279a069c007022e081405f802d015204ec70c84a7287a0b142508de100631214017cc8f0c9e1a54459402d817e081408b800701523864069802d083e00bc73e8e3b196632bc73c80671bd100be1ff80312a4a23c471a8149005e048c73b40318d7a00c2016c007287e034c09d8007022e081401680bf1c32054c2a8840f094e065c26981252959065e0918dfa82a714d4a049165036e0d7ca048163018e013420786e7220603ba0a4c1231bcd04962da821281a7001c08b8205005a02fc70c85b501520a2423d83e101a6107c0928dfd066a39e2092c41f08f60a242da81251bde0d1c48a412587fe06ac092804909a6052448a85151c56))))) (q (q (q (ReplayFast.packedGroup 6 0x66c05f80af091e0ffc0ee943901824d1447392910292176438184f70b6229ec324915d03d90ce60598e8a865310d4073ce411cd2039c72680fb06720ca4aef8df500d2011473284d3155638640468837107a210c87c8099274e39b219cc32901ce39346fa8aab066f01a419ace67048e3862198c48f032616ac28a88f527a50cbe7bd8aab1ea10cb626993a68433146c0c4959e81ab07fc2fc804907fe21ec46887430432035402540e79c8239a4196832901ce37d471492f51cc9039e7208e69065203ec196894f093a37d471485f908d62aacaef84b51c32399c2d291b10326478c09682df107e002c06b80e6865b0ca4196862b04d6190c2f68df513463902196c0fb0652239c02d8e651c8202d4aef8e1923c6399a194c0fb064f02cc6e3415f8f16057a191c0b5003d0c8603f847907cd0c7e2349470863b132c2f694d6843f18ac10f431b89160c2218cd08b04790c563b48271850e09c2189c46928e2125c17a865f08fe1ada187c4970c5610a43589475258d0c369a291cf28e209442ea40a38146300c3bd8b6e860f020c29783de8207027c41b40f781ee040a181c46d1b0908f600f84970cae4f9c306942317aa0aec323880f047907460f38b4b03a22e4a180ca3f003d0ba600f84970cae08243dc942284cf123c1748e5481ff14bc04183df09ce03fa04fc48f108623ac04f8583052a1ecc13341d183a22e62107c46b041d0bfe2e2878085df11342c586ad08510bb6235844f0f86171494e8233227e044c940423b8f9a114424b84b3077e08ca081c46b092e040a07bc4970a5e230407b823b05dd03d607a833909b1042623c807f1a9e042442d81c70a6a0d6426f406b82d6435403586c30e320bac3c184f0813336cc22885c50f86254c04c9584847716fc8e941c588f214bc1ef865d04be08ec9044013892e00b4948930906a25414009416785fe32d207bc46b092e020c2978167018e26046a7888507ca07141ac89f9063a137c17680f11f0e172407b42ff892e29b217ec4a122e10bbe2df846b092e020c17742fba9ba300a051c3fd014509464738021002e008c94885070c562a5c0d68453054e0ad4128873d0c890bd602a846913124ef420c41c78942071a177c50905db14bc04184df25510b9e0c3882708cd0b8e13593188557020c0b685bf0556157c6db42dfa286022a16dc0b905b305540ad83930a4d001e24a800685a309ac141860f195a4bdc2368bcc859b262491f86010c220b6c27784c326d5001614e957d000a1eec045415182a22362165c493191e11cc20b841b27da153c00c9132849709ac3078cad25ee1aac9118d3d0496457caa642c9a5f60bc43908a1c858f14d459d8ad0858b4cf409942c38bf2502a15cd16d2a8d0a9614182ec85430a745db429fa7ae211449e40b7850e02da0d3d08b034d0a660b283a48147015c05142918086344a13bc48f074d092628d824884eb17fc9f0422b84561222097c12f197509ce18b838e84e308aca14426d84564c52133cd2d003d09963e8801e84c308ac22a425f89c6321a0a7c471029d094e25182c8839b134c0e64245898609ca117c3ff0922192c11742138922084a120c5cf243908f610492a117aa04fc14392a4845f22bc025421da83e20fc41d887f10a208743bf822e846f1aec3da81fa845f19f41174235a83e214c03b422f80865622115c46d003d04be24b801e81b3036410280b3022e04bc0f6822b02d6045c0e4813703a6054c11382e5003608bc3d8422782d6300c11394a8825f0624097422f830e04ba115ca31050a0292114c4910ca60a740ff9115013d089e23c82f10e361c847f5422182a605140f64205840a3b3210fc493085a4c0c00b923e84270a74877927c840b036405f820504260a0c135860f25ee571413642139d06084c249849108d6371c768864b2bbe3b3c0c9887d1092211c4a0892112fe12d476a85a50d761ed4a868584842f0e3c18f4213905607da107c5c90f45081605f80d9040a3a0a104c60d29ad08166e38ea72bbe3b3c43e8845111e49f20fdc9ab031e2e320fbcdc71d6610d475e4001800230b20e9c00103a507d600091dc83e7000464e41ed80023e820f5c0011af907760008d808397000436341b98002397a0d5c00121050696000843c8343000421d419b800242020c5c0011cb905f6000904682f70004820416980023dca0abc0011e9d054e0008f6e8297000484241498002421a098c0011f4d049e0008f8482470004703411d8002392a08dc00120c504660009060822f000480340fb80023962075c001201503a60008f2e81c7192c248829d069a541c04e40d981b2038c0598e9c81c702d406cc0011fa6034e05780be818b000483f40c180023f4a05fc0011d8502460c9953680ef0b5c02280dd01b21044007812680db238c181406b88f214bc0b5856a80cf47ac91a4065894a06d416693d8806701fc23a80c480630914800402fa5224b5400a40078a6a0f7a000c001000d00b6315849d252251d4285400180ca00cc016802f02320002017c1171cca00b40178285022e0814018806b086601dc033848507fe00cc091806d1ca2064c28a864f27624edc10788ef108a247c48886c110da026c5e385831b5a395c4b6805b052a1ecc6f991b71c0a114c026826704d6189c104833280db019c0918031094e239c948805b09ee) (ReplayFast.packedGroup 6 0x9942d2822501ae19ec6cb84fe844b351484a415782ae413210bc069091635e484e42158106125c07b846b0a5e195c1ef4169812a05a409c81610776043e087903482d305a4108cfd1040f3f0c21a8e1882d3058400989010cc6025407b81690aa2022c41b883d108643e4103819329ba4ed48354207a89a41320b4c0131202198c04a80f702c2125c0b48207206a035c83642078802122c0e58513039b4edc93d41cba2d6061c1dd4169a09642546a2906a82c3240405981f681af0ffc06b415d8ef6193c52b8671039617bc2fa8411128a152c28b8519117d055e0c983ba81af23544758843186e192419840b18636300a04fc16106110186184812680bf1c5c288403f889e4eaa00ec3ff24ed004e009801f003a017c1308f5d1f2200fc05a8fc30312070caef904a807f004c02f8261003a3e447ae803f003e195c75983210162412c7e183d102d2158202fc03f003a004c32b801f092e11b47ae904d27c63e44183904b0dfe0c8c7e1403f9c820076009801f016a017c04f8061002600741308f4b007e007c7a883010312577c7bf81711eee16dc21f94cf0dde1da41388f56813f027c030c013003a017c00f8157016a0984042801f08da125c32b81372bbe13b40bf8061040e0f7a030c06113aa261c06b89c882af004c00f80b5002600740ae81cd02ad081e00f8657086a09942d2830f20d63f441248f9a82bb577c00f401d803a004c00f805f02ba3de41a580b51ea1057600e809f80260ce400f401d80be004c00e815d09da0c8c02e801f08da125c32b8137013e3f7484a811f040e134c4cf83de813f091c04f8fda82bb017c00e805d0026007c23684970cae0c1ca2788371086433c05a8095027209dc99a8fae803b004c191805f00ba004c0ae81cd0039081e00f8657086a0c3c0fad06d0dfe41aa0e6c0b3003d007600e8e9c82bb004c00f846d092e195c18380b31d9e4f8c748405f80be37d2081c5150b56040a02fc0130646017a04fc51509a605a4a32405f8026007c02f8261013e577c0ae919f1fb63e0429281698b4a09920aec261236220dc41d883d219e214487c8e65039a382204fc01300be098400f809f1c32399470486b5147e39b20abc2611d9a0c047488ed50d6a3a72073c06909163b344d28e90813f004c32b83211b8d017e00980e7003e11b432b8e191cce39940c985ab0a2a027c02f40e78026007c23684970cae0c1c0738e6702375064704410fa0da50647cd40e780260c9c00f401d9d9e00749c58ecc81ab3b3c74e939d1d21017e26988cf1222256445d854c8027004c82780131eba004c08780e700be00ec06a801300ba05ec7e183d1236220dc41d883d2bbe210c867883510ee43e48259337013201f47c8905304ae14d42db92351a86075421f844307aa0f640c390ad203a0a5416c937901722a2c7fa40d580263d7400980d5021f02d40bd40d58026039c02e805f1f86091c82640918b6e4e9c0ec83db1259017e009817b01663aca009c0131ef6017c05a809100be004c073803f00ba035476881df026e46c4a44883b2bbe18ac41a885111a613b484b955b170201f406e89590bba084412183250e1617f206ac0b300bd02460098f7b00be004c07380b3012202d402e8fdf048e4272048c0131da1017e0d5801380be024400980b115563a2a009c09100be004c07380b31d163d4467c8cf5086a577c7b58f77061a4d1415a8f7f26321dc42db935c8123054c02fc0130942039c02e805f012210d406a91b1134620dc41e85ed108643e404c810f0c56323c98c86330c7e0d0c3a086e5042e08ec128410f89a641cc9d3825481ab024402f801301ce035455595df1b26128464781371fb609449a2830d023e12cc84d82b3056e2d9c5b5880116c5035621a95df20d5024602f8aab00be023e042858e80d7193c92e86710fea209202fc01301ce017c03580b50166134c29d813509da3a746638137023e07dc9a282511daa12cc2db8b7e80d7017c07380d309a614ec05f80c109da04dc0fa8b53011e2d9202fc01300be577c0f4405f818a034c09a801301ce017405f807f064211e432e81dd018207d421a943911ce4d1400b814905ca300c1ec809100d6017c0f64091a522140c31581dd04e618cc28481350942169417781d908a621d415380d52392045a02fc189241e043a009c0131ef2123c00980e7007e017402f8d79065d017e04883390027017c08d8013134617b4269812d289a0b8c80940138236004c84a405f8122017c08dc11b01ce199c02e824700262aac7ed411b81ce004c048811b016a02cc37f8e9c82370894766849708de12d42d2805d1fb6047c19e409181ce017408d809102ae05a2048c11b1556024208dc15301a602460cd801301ce10d40489291018a05740604091840e046c08f80908027039c194833b0026017405a8f7923c63d42009c33b016a0cec19480e7042a11ac02e80951fba047c8d8944d106e20f498994711086433c43b90a10b4a4cdc0ec8faf07b2004c0b68550842b0cec073832900ba4f8c1238f81092e11ac1838649091e021401f809512c210d410a829526263f440c3862b11ce004c229802302da1f4c5ee433b8676054a0abcaab23c6055a19dc0e706522aac02e80c1048e066a194c0e706520ce402f80b3091e02d423584971d3a047c0c984b50b4a0b12194c329026a)) (q (ReplayFast.packedGroup 6 0x88a04cd1d9106e193c0098079102209f408c408f9252004a028c4e1247d00ce0518032806f39340138e088067023c017c033016a00ba019c0d3005f00dc059802f00663a9c74e80370cc6371c04c8e8b026e014408f8293014b06145a640998026330c66381831d7a1954033c295062501460098dc70c9e3b3404c8e9d1986331c2348e8b026e094402880e71d79014629a8e8b023e3b346618013063e22842d28ed50ee2019c0c38051003605540ad838507122dba028c46908360b342f6834923e900be0198ea7006e3a7433180131b8e46cc7458137023e00bc755829305ae2d8497d82f10e362da2017cdc7005e3a4405e8b9d2bbe3b3a017c0131b8e0174661816d055600bc7678ebd10fa10040f78844806f00cc05f8051018a004c23a81170c9e03040f580fb00ba029460181e5023200dc200848b03360a7c0f681c702a604dc0e982c905ae1bf2052c0fb0182004c6398735044101460098051022e03041728c0301f602940f6814529a2054c17e819a814b045c06080a502a604dc0e98226806702c405a80328163034c019c033014720ac00940998026371c74e8ecf091e145443e8845115a10040c18ebc8067026405f801308ea193c06081eb03ba0a0406a819b0942028c0ed8033051607b40588118814703ec009847500fe030429d866302a604dc0e9814503da358c05140d581f601749c9826303a6244414582fa8133026405a80d30133035c00980d508d2026425084b481af035404c85bf03d1035604c84a1002607740f580c1017e031403f8a29217645c40e2815303da051407d40998026015c04c80d5063e004a06ac01300ae02640098469092e015c1cf80b31b8e3a747678ecd10fa21144328cc72366106474585550106035204cc0c1033602fc062848f0c9e28a4601819703da0a0486a408b83fe4edc40f880928a1000e28d85b70ee248d4a6789110006433ca9e4067823e436c1628875087e019a01bd4dd1222210c43e861f0239004e01b817b016a00dc009808b02f6355c6ad8109006e3f0c826848f0326026475981711c81026601b80b302f500de01b80cb016a00b601b80cb011600b404c846d0c5603da04cc0d7006e032c04580131b3a368404c40d7805a00dcaef80ca805b00b402280370196022c092865701ae38647ee805d03f204ac7c040d7806e00b408981250116025406b812f0272513c41b8843038251f2097c08b0cae00dc065812b81060c3c13640d78116127473380d71cc904967ef8e6906964272089c08b006e032c016809500260854089865726261c0a089d09d28323ec2016c0370116004c01680cb2bbe12746478135013103de54b812e805b022c94884f711ce008400b8013005a12fc262910104da3b447ef8e69213a05dca3590968197007c0d5403781962aac01b40cb826a032c01b80450cc6022c24e8013012a239c02d8c8f268a043c07b846b2bbe51c40b381390b4a05e4996944f0aa2123c41e8fdd214221dc116410f893a323c04c40cb806e2aac0478037806e02d40694037826a00dc1ff808b002602cc6638dc700ba193c0658e9115023b3c084d5df0133239c01180988197004c0598095042a031c663808b01331274473862b061a005c03a842929d24d1415a864526da0d143994037826a02fc04c81ed01f601740ee83ff0116004c04a864f1502066c08480cb0f8612743158273006e42fc9a18461054653a485781bd07da1cfc91385a30c821c5c0d640cb818a05242ed845f0196300c0ba8285175d04260f68013009a01fc060808b012a0c84172817708f2559c0928363180616540a440ef891e212c00e4099811618ac04a8013093a077408480c502c6031c07d804d01824a44a3a84f728d6066c29a940901de221488186e103c24db4956408b811602d4480408b9202004c0b0810f01160264089903520de3f447cd804506020624a279073107e20dc41e8827219e21dc095906b0a3616dc6a394cf062a4092095c3031a9a4092089c20700d2122c0098113209e3e440c4812b127a412c422830310ca223c6a6901c8133022c08781611202055c81a8fd11f36513c41b883d1086433c87c95df20d6569ca9e9073001202620abc2072bbe044c825812b1f21044e022932f086a3822045c10f04c2522410880950026240410a810f0a6a031c1308161092e022c81a8d7120d635bca27883f107a22f443b8157204a066483985c50f864a742d081130a1a06dc37186ed0f5e44fc40a833f0e25055e6b78d710a6a56bc8b58349079206c49a481fd03fe400413f8239134d022e0b080950026240410a810f0a6a055c82581cb203a1dec80e8161012a004c48082152096043c29a80c704c2020c1dd808b030e20fc41e8ad1117a21dc1a4819906e6414c1ea82ed05fd055e04a8013042a004c29a8045039601a42458551011a4cb441f8837107a061c45e884321f22b441a4956102ae1dec1b981cf05f215e20abc0992135043e0b08901012a05a40878fdf1f863f747e88045091e01a40ab81392659055e23686571f86125c0098095010608541ef85130a7214dc7ed80450cae349469082650b4a45b439b410f82c202541128139021e4ed44228839289e055a112c16902c2240424b8013012a0854112903520da035c83542258106240424b8157008a085c32b846d28ee0f7c28985390a6e) (q (ReplayFast.packedGroup 6 0x4c06880f7002600546ce827c81a702440698fbd0eaa3f82069c0911fc2034c0028fde81a70b44058402d812200b47e880d5005a024406880d301ae039c00a8fdf01ef0ba411e40e7812200b406a8fe081af004c7e540d3886a034a06ac0d3005a024406a90cb1f790356069802d016202444158fd1086a3f0a069c091005a386205bc0051cd100b60168883016e017472640b78082021c41b8843005a1244449403191d6210c24880b6805f192c875402d805a010401880d5005e122c03480d31af2427a069c041002a0c6410b402f81aa00c404880d3005e07d402140d5806200b406a9071002a41bc8358261020a3e6a06ac041265e035c00a80d501620054020932f00d2122c200846901a2047c11e831f10563ec42d29015010e0f8c29a82c5151607fc41f864905cd035e02080bd010e20dc41d883510a239ac42190d7052a01042458069265a061c29a8401016211a408f807d04ae20ac80b821d041a0b6c81740318162577c01840d59cd209847044031812200dc0698091006e01a4123909e805b00b40099051008200c4016903481a7099c83e40bda13204147d94031a82e021a016c02d017a10d40348030817b00b48d88837108602c472695df10fa41b2018c0b108d621a40488334805b00c421a8091081e00b44418e6a80630244207802d20e200c405e84d3134646c441d8851136620dc421884125760ffc7298c9715de06942f785f50a2e146435340bd80620244207802d20ee001483c4031817a220c05e80b109220b4401840bd8122103c0168e6b0122103c016843520e102c605880fa816f16ac28a819304c627849e940b1a57e025c95d814a81474fac8d84091816a025c0a5829d012202d404cc14b012f0054065409180ee124495f90ac811f00547354077816a03ea027c513028233ca01ec84f111e4ea406d402b81d2052c01581ab0156023c060402b8056052c055803d015202fc2c080c101f6300c8ec883f117a0a0c656860f25ee0b54ae2876906ee052201ecd8b0232045c01e865300ae03040278b3f02f5013e0ee87a5050e127c0398477010207aca2780c3107a0a5443b804f168e02dc5a186ed0de214ac17b81e1030e15940e9945e807b045c6c581190182300c02b80fb007a127c0f581dd011a20fc413807702f656a40f6852f025101de07d803d011a20ec428883f104e11dc0f581dd2b5207b407f815303a601da015c14b0156030401581ab011f02a4126402b8056015e05480be805700ac08b80ab0182015c92d93710d5613b4000813703a62d4a02bc0ab0056045c141814b1b1604640398c0324b603ec06280c123b220fc413817b00ae023c3a6805303da06d45688333069207f4505402b8152052c05f802b0356093405580c08057031407d814b015603046c591d9023220fc41b883d00e6209c43b90f92b0e2b0c14a8b43030e00ac6018287012205ec04b81ed0df6066c2e988df14b6226204bc1eb03ba070c80681528123030407d8d8b023201cc06291d9107a21dc87c883f104e561c56182951686061c0158c03050e194c41b81eb03ba15140cd81b5037607b409091c7236e1a740a485db08be3092015c0c5005607b437d819b11be35da047c13703a600042674057833605ec2a280c4808700540928e291cce386473280430326040c0434037806600bc00a80cb002611a424b8095006e195c4cc83070aa204e402b91d9107e20dc4138843219e05bc6a68fae80af38a47338e0900861b3201bc015213a0054734805d1fbe032c009831f236616940ef833c806700cc00a80cb002602cc18c8ed08067004c00a80cb064e11a405a8033006e26640598eab1d9e3a7474891a1219a05ba01bc015295e032a019c0cb092e02cc18386571da100be00a80cb00264b640598ed1016a0492013ce192546399a00ac027016a00bc0198057107a43e443b883b106a20dc8678843107e209c8d5864f004e00540098079063e09f42d2803700ba00e40479293052a0bcc18980990ae22284048906b1fa23dac83990db266e48d40c380971f36110c04540918c9e4a4c14b829b03fe09ec01c805d13fa236c421868d0802122c9da881f276e061c08084bd028e1d4c0458d0d1e963e047d68fb5023e4e9c10d806b012213543118424813300e402e80991fa20d2c836408f8026009c18f85a5005e00cc02b883d21f220dc42180151f7a023c80888a120321dc49d3831d1aa500de02b8837108620fc4138e191c52393401b80430802122c03493b5030e022a02bd41f27b5009e0098079006600bc08b80fb0c9e010c8ec81ff00ba20fc41b8827108609ec13e81190802122c9da881f276e061c0a3808b03d900560098079004e02d401780270066004c8d980152bbe015c02e803923b220fc41b88271086023c04c8fd1266241b204cc843012a100424593b5030e022c09c408f9f7a4cc480940579bea0cdc72640278c9e00cc0178013022e03ec02191d903fe017441f8837104e210c13d8349002a04642008027276a207c0608187028636540f6402780d2122c2008043283e009c41f883703da209c4219341011500ce02b80b50065015e327802f011e00cc07d80c523b220dc04c819b0942210c062801300f2015c30a826b04fa0464200848b276a435c4548187052a144c28d89970c8e106c0f68245297a11443b7815b027e) (ReplayFast.packedGroup 6 0x2bc060800d0132124429d802702a6000414e8653002203ea013c00d02a6030404c8491053a194c07d81d300ba00ec04e884529b200f2008c05d013a009c422400d81320134022800d180605d41428093089e0304008803f018e0564a038349030e023a01fc0990356002409390cb02450046060800d18061cd40228099092200440258131037205f402e83ff0ca60a7a008c00d180601340ba828501260b842278045027601fc04b853b012a031c14c9407110a388c0d881dd0682441415688f9236e017c1d4400d81820034026809909220044325877b00ce017401f829d0426027403088450502464c4478ba70ce24eb415a9266807f00340088067009a031c02e80990c9601043bd8367027601fc04b8095007e30a429a81b703624eac0ee804e807f0d9c10980eb0502340c01f8bb280cf026432580410ef60d9c026813b00fe025c04a804b018e07cc0c58c290a6a06dc0d893ab009f0ab4150404b813200240f64011808a06aa006c045035602640b18491061207b2004c009001a12440088008808b13ec1448c0307c203ec060805d0132124414e809d108a21949bf81ec8013146c3258491053e2bbc004886d2a79010e2a0928a808353741318910802300449a74031a3f609e2016c04b111a49f2013c03b023e00f2002c1ff069a21aca8740038006124414e865328d9000e01680990006005400980b500f2001473480271b4246cc0c191d920de20dc245884300ce42b2002c0050132577c00183190025000e7358099006211a4828846d214601a4235909923b220f443b8837108620fc8d58003214e010c81780451f6606249c1819d28fa110414a8041021a405a022c043205e0264018846d0006429c73590a323b220dc421844f1b5200b47be8da5000a45acad78187036e06c41a4947d215e4d2414a84b903fe405a021c099006211b42349051000639ac851846b2132476441e90f9107e46ac6d38da302b9000e0348e6b013200c4235909923b220f487c846920a211b4851844f005a3df42db8003274e48d47d98411087e15e40b88b0f205d00c60168f7d1cd601a40028099092a1d2ca6395df0b4a429c84c91d9107a43e401890a300064e9c91a8fb3099610fc289930f02e241440c3916b082215e42a8403180d239ac0028099006241c4aef909923b220f487c8877107e22f424a94c7214e1d2c2d281071b5200b47be8da500720174845855905a2414480b83ff151602e4021902f050e011400b842b0a060ae2021c005013201a4aef90991cd601741689017005a3df4845905107fe2a2c05c91d9107a21dc41b90cf107e22f44138495298e429c3a585a500721ce437780431f650116042804f008a132c0a84045839203248b686832a8e154407a8199030100c67358031086a4142018c00500d239ac01c8031265e3ecc29a802d1efa122c02e8099092a01b426584e52132476441e932d21f2061c9d3916b008a0b1a036c099005a4c3c7be4031805a01b47be80312116428a028c05500a21812036c4351cd501a60368098808b1714853403180264142013cf7d002a3dea002c09101f600c47208469004e3294650802d1bea001473482a50eaa38a2018c091004e399c0348e65008a00c403b8e1880d302dc0518e41070203ec0518e4108d63294650802d1bea124404d80691c9a124c07f811a8137026c96b818713023822051c02d059d02461bc8026811f08a408b406d816a3f82021c513033101062fc812d218e19c403d854303a9009e013804100ba427c24780391af23f8405a814a8083010405a8096808300540928013006e0c62013c08f1cd239ac0208037002639940218115004d01060478e69064639aa018c087006220da016c0d501a600b4247819302e20102016c02d008303540368e41277e39aa016c0d501a6047c036802d016201042f585a505a2024405190512132405c11a828d050e1542048c04101620b4406a95df01ae427a020c0b1005a0354069811f00da034404881370926039c25a846b09da010421f849120a2428c84c84d313462e0c3348948808302c401691b101ce03dc068806d092612d423584ed089e0354069811f00ba010441d883500fa214441b8843012204dc0428133215a0a5408080a501aa034c08f805d008220ec41a807d04ae20dc42190ad052a02c4042809101a204dc428802d092612d4227846b00da13b407b813302020b040c391b707d20fbc05e83cb0b42530485040bd816211ac227884301aa034c016849302064aec05e4103991e056c854802305a6449a080c1cf030e095c08f805d01a20af40f3899b16f205fc0c28385073a4de40ad8b7d0172150c106901081ef02c40168493096a11ac06a80d3023e0174020883b106a01f412b883d21f221dc41b884300da03440488137010a2d545c3810103b20614a7790ad07aa0cac14a82c1070a0e5c1ce8b7716e603dc5c44101887e124484f90512bbe480484c40e7816212cc07340f78e4e240a073c0d501a6476441e90f9016200b4036849306f2427c82890a3298e577c853832d2131035e865901280db02c4016849308d212d42d280b11056035406980d7023e0174207802d084201048ec8837107620f4421883510a221dc95d807d131a075480b8da70342096412d818d032201b206bc0d51cd602dc92d8e2901aa544473540d5805a)))) (q (q (ReplayFast.packedGroup 6 0x10ac31480210ab2023c01f803901ea14ec043883d21f221dc01a84cb09da4d942a386830a260aec32383bd261603b4691818703ae00441ec8068806b023c01f803901ea14ec043883b106a126c647837f0dee00d4323930b0e1e1cf4341868101a60af463e81850002042c03d8d4316b61fdc818403584ae0aec137834100fa55bc0798000804b0d2407a8a3f0186028c047849b191e0b442f5803f0072140c283858b0b1a161c012827501b615f469180b700b24c2c51c803501e2016c2138001100a190a02cc647255a0ad415f83d2806b00fc9858a3901e2000402c80cf130e00d2080d5870125036e134819501b5030e2f5908b0c1a1c8c6bf8017027e52849528195034d002651f849b191e17ac23680f5001201e430687231afe551c00b84bf2941002624d8c8f05a217ac2d2846d0146017c143849b0072024c043828d0ca620fc03b80c3104e561c1a495af0162424c29286a30d3a132c6178a630192002415c40fb92d605b43c882b1019a4df43d8403f81f602b401f40ff904e21fc0ff95aa800f020c003407f80fe155451040f7815a00aa06ac0d50e9503d605580ef816a009a075c1490ee2032a051c0ad026a028a074c11f1a85039e07480b501d21264073801501d212642d5809081d300ac252802681cf128c24a802681c702cc013400d8166003206dd10326da078432340d98c1a0824aee863f04de33fa06bc1f101210356234805e81a7528c09e9339119501ee5ac807b1749034612f84710cba0c1a038c2a900e209ac9bc83ef07d2094a063c0810d2d02f64b3943c8003000434340b780020f1a058c0011de902be000819e814b000479540a38002335a050c0011dd102760008ee681370004778409980023b8204bc0011e4902560008f0281270004784409180023bfa047c0011d0502160008ef680ef0004772406d80023cf2034c0011e21019e0008f0e80c30004786405f80023c6a02ec0011e45014e0008f2880a30004780404f80023d0a026c0011e59012e0008f0a80870004782404180023d1a01fc0011bc100f60008ce4806f000467340338002338a018c00119c100ae000802a805b1ed424685b12aed009e00080e8800b00ec0024025804a093c9e7401580023ce2009c0011e7500460008f3e801b0004346802a8017000479b40038e7e191a000c001001a000c05980c48007025400080030022003406c8a290aa2025400080030022003406c8479001602cc68180fb02d6017407181ec8023003400580150166052a006c00b002a00040018095040a3b4a005c00b0166002c0008003012a08147668ed3016a577c01b400b8016000406280970296000404a820b00060362005c011001606ac00680970002025403f828f262e0314518824a8023002c05980031da200040018095040a3b4c96c80128017045c00180b31d4d001608f80da800300140598000801314cc3ae83de800b001400880010006330c7688ed3198e192c01e8e9d00163b3c6e386ff01de00240208e8b1d663a44755857b05e9002e001800100163acc41580031d4e0004001800b1d6611a424a800500223b4c768927d21fe24d486e94c71da9002e0168003000a00447698ed100163a9c1ff84910c960a7427c81ff0085002e001800500223b4c0058ed5053a00042e280271d16014c105802d099a13441ff8495007a3a742488ed10c96331c6608cc5198602540198eab06123a4404180c7285a061c0db81b11b8e04cc156823900ba00fc42281a910e622b42808201040614f436d81d71802222c1eb825c8017000c0138e8b005a132c1ff803d1d3a00140088ed309223b4432580311d222c2400540318a364e34ad3400b800600140088ed3053a3b443b886bb007a3a74248864b0a763aac0b983d9061224d40188e91108643fc1a493ad0afa002c050402d8006009c745803d1d3a00140088ed31da2192c0168ed50d761dc49d3891923560b0c3358ea70bda09ac5538172805b000c00280111da63b44025802d1d4d012e00085c50006009c745840f07fe125400280111da61244768864b198e330c02980331d561deca15851b1d22020c0638dc7007e233c08885ed03ee09ac32383990e7e0116a9c82c6807f210c001800500224aec76940338002171424a8003007a3a74663800500223b4c7688cc3012a0fcc01980091d2100ce29a8e2302ca50b444291a9036208e41579378804f103c1ff8003000a004476984911da2192c29d80d109a613b401388a9045e233c4888ea712b2152c3bd86691d5609fc6114027800600f474e800500223b4c768840f0a76034427684d30002009c35d8ed50b8a371c09b811f16a62dfc0c2853f170a0e745b240278006103c29d80d109da0ffc01e8e9d000a00447698ed10c96124410c84d31982331400080271daa4e9c48c91ab21b9009e28c851709a6034429d85c518b62f6c29f81850a3a31741b383890bea17bc1ca8c3f117e31141d688b68023000c00a8ed0800b000c00080271da6004c19392d91d4e331c661803d1d3a00cc13083011d223b542db801108820014755822b00a2178474540118006009c769803304c23a440c4851b002600040088cc719861b644d28d471d163aac1158050807b02d4000402780060004008829d09220274422888f05a249f47534011800601746e340018002003600180be8003) (q (ReplayFast.packedGroup 6 0x1a340014007804e02d43468005004a025a002c007000a002c0009323004d001e002801300be038c04780270016000401f8aab012210d404b84932bbe506c4bf8015027206fc008944f107a21dc11f806902f2059c5cd86bb00d900160138009002600cc0038005012d001e29d80030002009c0c180b5021d00160008027000a1f6401f8003086a125c02f930f063e090426580d7005100160088771007e000401384350006017c02a8989063e17b42d28d528003000400580270166003400d800500be001c01f8027086a00cc01b809709660942002c01b0b4a023c006803f00ee03d42b88091000a132c00e400581d246c441e887721b60ec408f90f91076214441f88270076519442c80dd0a9a0014223836f001e02ec057886f116a0d4c13d401d801a03d403b803f000e009c04880010632006c04794d70bda46c441e8877107e46ac013811f003a01ac009401b801a03d409b8027000e01dc000831f0abe13b402f803f09a6024421a8135023e025c9a28b7f0b6e0042006c02d001a017c00a807709a6006a006c0150002002c0018027043e003404b402d8002002a006c00d00ee000400584cb0037009c05a809112ae0022006c001001614542438401004e08245108013039a023a000c027006200f40008497043e0c7c41582e90b4a172c03b8033002a025c01b80910126004c200848700fe011c047803f283e018c08f82df107e20dc0c38139104e022a000c06d000200340474001807a009c077802f007a009c018801b01de04dc01a803f0002124c036846b12fe010c020804f01421ed4415802d0096021410e8083205a063c0224043806203bc00d8035004e00fc0008137092625fc01c806d08d6192c25a85a50086027485091b10d7620f40fd91bf10ee1f840ec4043804e006c249846b006203bc01a803f000204dc4bf806d046e004200dc0ef012200fc00d806300ee038c0248027011e00fc01d803d10560004018846b002a024c009821d008601a2024c08f01de00f401780268087009c01e882b0126023c0778137007e0004036864b283e15a441d80b1106a05b4107807d0022095c35d807a803703bc09b803f000201b401e80310132009c415804300a600fc024898929ae24fc00d84cb011e218c06f809b00ce2e540b6820f0fa64e840264049807e00ec013882b008611ac2f6860d014a02cc325808f0ad208748d7809b00ce1aec107804c807b00d403b805f039200c409b803d00da00fc08f80490392009c235801501c6023c21a8097010e124c41b90cf273a02c40418025002625fc008818f11461ed4034804582da2d72012c02701c60094047403d8392017c0188027002a00f409c80b10a424614004403d804e125c01f811f009211ac18386570026038c0478435011a025c41f883b107a46ac41a88772626239c008805b00d601f42f68257263100d607a80908063577c013402f804a001c1048b3f0c1a12dc8458137005e116425892b903464b4415e9163029e158c0df857503a20142017c20909ba138c306807908da508c4bf80d90aae1a043979300804b009403c85eb0c1a0b2a012c49308da00fc01c800700da02444bf82d1002a123402f801101260ffc3da8653011220dc44d80b10106506c0c78001026e01dc5b88235050e01a2004c0b3011d001e01380032bbe002a001c02501ea02440158009006200540498495007e038c0478039010e20f487c883f235603d400480070a7601b4415826b007a04d421a802929ea00d41b3877b005e17b420886430a96146c00880970162000c31780d3008a0614276800116a500d601f80e3011e09ac01a85ed0822154413f8aa704620b5403b80012b1500d601a8550807b01742e280d4806b09ac01f80e3011e002409a84351346236401484cb29ea004404b807707e6057c0649321154d00c603680070d761dc4325803f01c6576c047402580da001c071808f0522038c003802500da023c2fc83ff0c96507c46c883f106e46ac413866d0ce21504454869d226900960158009004a00a600e8014804b035400a401d8b8a0042004c06d000e038c047803f0056002401e80310a2a192c01c80b50122021c2d58837299e431423287770ed61014201883111ba0682004c48d0c96007442091d8800f00ac009800701c6023c004908b0412132c03b894d0b4a039ca114009800e038c047806d0a8a017a003c0150026001c071808f00da00ac01f8009012620ac00cc43500bd002624a80f5086a02440318401151602e401c8089107e20f4420882710ee0c44ac385130a360d2402f80b12846422c0ad85a505ba01da003c015012e038c036802b0936023c01f80390a760b440048087107e20ec4138835020200a400c80070856016c03a8034800f0d2407a8a3f0186028c24d8c8f0bd6140c012800722d9006607a8a3f0186028c24d8c8f0bd611b400b801900b100a607a8a3f0186028c24d8c8f0bd611b4011802900b352842ac850322da009201ac03f01ea0b44047849b191e002401c853b010e20fc413883b147e030c46981010692028c41e90f90bd6169401a85ed000e45b41bf84cb0a9a104c04a80ff00c1001e51f846d093603d432d85590a66001c0108181294227042c5958e806b00fc04780f50a7628fc06180910692028c01c8087107620d416885eb0b4a11b424d80250852) (ReplayFast.packedGroup 4 0x240a6803f00560314075851503c6015a008c001094a2552004c00100220014004802b003e001c01f81ab033602fc06291d9106e193c408801792ce0462004c005005603d400280c100060004252852f002e50dc32e847101ea00148d9813702760aa417980d1001a02a400f80090b4a001c01f81d3002a0064287830501f60ac41498c03241247643ca883d16de21dc0ec83d506de0b04a808b60803300045a1818703aa45048ec40178002001405e817a802702f4000400980020014009817b017a002200ac005002202fa009c003000204ec00482a905e61294006852f000e4604a1b879524120ac44b3850e802302a4000400f886a00fa006c00106160c5c0d78cc88017032c015400981ee0002003c0010012001c037807301ea001429a802b00ca143437682a922fe008c00b800d08321144070800a801b0004002800700e62402005c001036a14d40ad84a323aa03f409082d906bd002600080ad0002000c2518535036a475407e800b014e2d0c01180170012056c063890101ca106c20c85e31b6e17dc330400b80020aa401540098002008cad9816d036a14d40ad89750aba08ca003c0010df60aa407b4005815a0002001c08100030014000908b0006006401f4003812e00140018657004e0c3c473802104d9000e03680070016))) (q (ReplayFast.packedGroup 3 0x159a006c00d000a0462006c0050056259c000400b800a000c0f64009800202b40054007ab720052001c001015600140158001000a04ec15482f3094a003400c801f0a5e002400380030026114c35b862d0cbe0074011801b0366492c01083ef249e4ab2011c001003a0aa400480190a5e001c0018013000a0df4010c5d90a0a052200ec0010552129400480190a5e001c00180130d6e197c228845305e6001400f813b0e1e18ec90487a9019a05b45ca94c905d60b02009c7d301f2006a001c001055200240038019000a0bcc2ec800100061294297800502764604009817a803734740004019800e00140cd8001000a) (q (ReplayFast.packedGroup 2 0x45c18280c5013e01c46014007801200143278015007e00e4043883d21f220fc413887f03ba002c0cd802b00c6100409d81ff000e2a2c13d8153069a0154601800d0292569c062914509ca05e42f69360801b000402a82a9002242fc4a9862708a249bc20c400b802a002401f8039001614840068401090e) (ReplayFast.packedGroup 1 0x1ea00140158001000a005c002800303da00040028009002a003c0bd800b027600fc01c802b033603040ee8087107e20dc41390cf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38169 : (runProg 6 (evenMask 217) (s38169,get4 s38169 0) p38169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h21 h22 h24 h36 h38 h44 h68 h72 h85 h88 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3284,(R (R Z7532 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4206,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5333,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2570 116),(R Z6768 u68 68),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3496,(R (R Z7798 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1133 88),Z4398,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1960 37),(R Z5969 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u120 120),Z6893,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3713,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1374 27),Z4644,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2196,Z6250,Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7077,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z721,(R Z3915 u22 22),Z721,Z721⟩,⟨Z1532,Z5024,Z1532,Z1532⟩,⟨Z2404,(R (R Z6604 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3181,(R (R Z7300 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3319,Z7695,(R u65 Z24 65)⟩,⟨Z918,Z4258,Z918,Z918⟩,⟨Z1765,(R Z5462 u22 22),Z1765,Z1765⟩,⟨Z2594,(R Z6791 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3568,(R (R Z7826 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u88 Z1180 88),Z4460,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1998 101),(R (R (R Z6002 u44 44) u68 68) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,Z6944,Z2824,Z2824⟩⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,⟨Z1394,Z4682,Z1394,Z1394⟩,⟨(R u37 Z2291 37),(R (R Z6322 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7135,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,⟨Z1548,(R Z5076 u14 14),Z1548,Z1548⟩,⟨Z2432,(R (R Z6644 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3202,(R (R Z7370 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R (R Z7741 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u27 Z944 27),Z4308,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1880 37),(R Z5689 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R (R Z6841 u44 44) u68 68) u108 108),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3614,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4508,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u121 Z2096 121),(R (R Z6073 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2873,Z7007,Z2873,Z2873⟩⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,⟨(R u91 Z1428 91),Z4724,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2335,(R (R Z6506 u44 44) u108 108),Z2335,Z2335⟩,⟨(R Z3101 u108 108),Z7160,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z773,(R (R Z4130 u14 14) u22 22),Z773,Z773⟩,⟨(R u91 Z1584 91),(R Z5125 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,(R Z6720 u68 68),Z2464,Z2464⟩,⟨Z3241,Z7445,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R (R Z7769 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4348 u22 22),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1901 101),(R Z5843 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),(R Z6861 u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z485 u14 14),Z3656,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1350,Z4548,Z1350,Z1350⟩,⟨Z2152,(R (R Z6141 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2932 121),Z7044,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z701,Z3861,Z701,Z701⟩,⟨Z1496,(R Z4953 u22 22),Z1496,Z1496⟩,⟨Z2373,Z6552,Z2373,Z2373⟩,⟨(R u121 Z3144 121),Z7252,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,(R Z4166 u14 14),Z809,Z809⟩,⟨Z1629,(R Z5171 u14 14),Z1629,Z1629⟩,⟨(R u121 Z2516 121),(R (R (R Z6741 u44 44) u68 68) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,(R (R Z7472 u44 44) u108 108),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3296,Z7540,(R u1 Z9 1)⟩,⟨(R Z878 u85 85),Z4226,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5361,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2577,(R (R (R Z6772 u44 44) u68 68) u108 108),Z2577,Z2577⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3512,Z7803,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u88 Z1137 88),Z4412,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1970 37),(R Z5976 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,Z6909,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z4658 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2217 u108 108),Z6262,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7088 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z726,(R Z4051 u14 14),Z726,Z726⟩,⟨Z1536,Z5040,Z1536,Z1536⟩,⟨Z2411,Z6618,Z2411,Z2411⟩,⟨Z3187,Z7343,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R (R Z7712 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z927,Z4270,Z927,Z927⟩,⟨(R Z1812 u100 100),(R Z5492 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2623 116),(R (R (R Z6799 u44 44) u68 68) u108 108),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3574,Z7836,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1184 88),Z4472,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u36 Z2016 36),(R Z6009 u68 68),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2830,Z6982,Z2830,Z2830⟩⟩,⟨⟨(R Z588 u44 44),Z3762,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),Z4690,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z6362,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7140,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨Z1552,(R (R Z5089 u14 14) u22 22),Z1552,Z1552⟩,⟨Z2438,(R (R Z6648 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3206,Z7375,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,Z7746,(R u1 Z44 1)⟩,⟨(R u27 Z954 27),(R Z4322 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5735,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2700,(R Z6847 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3618,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4524,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z6078,Z2112,Z2112⟩,⟨(R (R Z2885 u24 24) u52 52),Z7014,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3830,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1447,Z4732,Z1447,Z1447⟩,⟨(R (R Z2353 u14 14) u38 38),Z6510,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 Z3112 57),Z7178,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z777,(R Z4138 u14 14),Z777,Z777⟩,⟨(R u91 Z1591 91),(R (R Z5134 u14 14) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2475,(R Z6725 u68 68),Z2475,Z2475⟩,⟨Z3251,Z7450,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3446,Z7775,(R u1 Z101 1)⟩,⟨(R u88 Z1026 88),(R Z4358 u22 22),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1932 101),Z5850,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2764,(R (R (R Z6866 u44 44) u68 68) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨Z1354,Z4598,Z1354,Z1354⟩,⟨Z2163,Z6146,Z2163,Z2163⟩,⟨(R u121 Z2937 121),Z7050,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z705,Z3868,Z705,Z705⟩,⟨Z1501,(R Z4960 u22 22),Z1501,Z1501⟩,⟨Z2378,Z6564,Z2378,Z2378⟩,⟨Z3158,Z7257,Z3158,Z3158⟩⟩,⟨⟨(R u72 Z814 72),(R (R Z4175 u14 14) u120 120),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u88 Z1634 88),(R Z5181 u14 14),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2532 121),(R Z6746 u68 68),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3272,Z7481,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3303,(R (R Z7546 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z898,(R Z4238 u120 120),Z898,Z898⟩,⟨(R u36 Z1726 36),Z5402,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2581 116),(R Z6777 u68 68),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z290,Z3521,Z7810,Z290⟩,⟨Z1141,Z4424,Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z5992 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2808,(R (R Z6925 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z555 91),Z3742,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z4664,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z732,(R Z4062 u22 22),Z732,Z732⟩,⟨Z1540,(R Z5061 u14 14),Z1540,Z1540⟩,⟨Z2417,Z6624,Z2417,Z2417⟩,⟨Z3194,(R (R Z7355 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R (R Z7717 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z931,Z4286,Z931,Z931⟩,⟨Z1817,(R Z5507 u22 22),Z1817,Z1817⟩,⟨Z2632,(R Z6829 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z394 72),Z3579,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u88 Z1229 88),Z4488,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u72 Z2046 72),(R Z6022 u68 68),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2853 u120 120),Z6993,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z592,Z3786,Z592,Z592⟩,⟨(R u27 Z1402 27),Z4708,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R (R Z6373 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7146,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,⟨(R u27 Z1559 27),(R (R (R Z5098 u14 14) u22 22) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,Z6666,Z2445,Z2445⟩,⟨Z3210,(R (R Z7380 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3415,(R (R Z7752 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R Z4328 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),(R Z5748 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R Z6851 u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,Z6096,Z2134,Z2134⟩,⟨(R u57 Z2921 57),(R (R Z7019 u44 44) u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z647,Z3837,Z647,Z647⟩,⟨(R u21 Z1467 21),(R Z4910 u14 14),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨(R u57 Z3123 57),(R (R Z7195 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z796,(R Z4146 u14 14),Z796,Z796⟩,⟨(R u91 Z1598 91),(R Z5142 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2482 u108 108),(R Z6731 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3259,(R (R Z7454 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R (R Z7780 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u21 Z1053 21),(R Z4366 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1936 101),(R Z5870 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6871 u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z508,Z3689,Z508,Z508⟩,⟨Z1358,(R Z4608 u120 120),Z1358,Z1358⟩,⟨(R Z2167 u108 108),Z6202,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2942 121),Z7059,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z710,Z3879,Z710,Z710⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z4965 u22 22),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2382,(R (R Z6576 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3172,Z7266,Z3172,Z3172⟩⟩,⟨⟨(R u72 Z818 72),(R Z4182 u14 14),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u88 Z1646 88),(R Z5191 u14 14),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2548,(R Z6754 u68 68),Z2548,Z2548⟩,⟨Z3276,Z7522,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u120 120),(R (R Z7551 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),Z4248,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1760 u100 100),(R Z5441 u22 22),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2585,(R (R (R Z6786 u44 44) u68 68) u108 108),Z2585,Z2585⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3538,(R (R Z7821 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1161 21),Z4444,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1988 101),(R Z5996 u68 68),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2814,Z6937,Z2814,Z2814⟩⟩,⟨⟨Z566,Z3747,Z566,Z566⟩,⟨(R u91 Z1389 91),Z4672,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z6290,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2978 121),Z7129,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,⟨Z1544,(R Z5066 u14 14),Z1544,Z1544⟩,⟨Z2424,(R (R Z6635 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3198,Z7362,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7736,(R u1 Z36 1)⟩,⟨Z935,(R Z4298 u120 120),Z935,Z935⟩,⟨(R u36 Z1831 36),(R Z5604 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2677 116),(R Z6834 u68 68),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z406,Z3598,Z406,Z406⟩,⟨(R u88 Z1238 88),(R Z4500 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u57 Z2067 57),Z6038,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2857 u120 120),Z6999,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3814,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1423 91),(R Z4716 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6382,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7153 u44 44) u108 108),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z768,(R Z4122 u14 14),Z768,Z768⟩,⟨(R u27 Z1570 27),(R Z5115 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,(R Z6714 u68 68),Z2455,Z2455⟩,⟨Z3234,Z7401,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3432,Z7757,(R Z87 u68 68)⟩,⟨Z992,(R Z4342 u22 22),Z992,Z992⟩,⟨(R u101 Z1896 101),Z5752,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z6856 u44 44) u68 68) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z480 u14 14),Z3641,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1329,(R Z4540 u120 120),Z1329,Z1329⟩,⟨(R Z2140 u44 44),Z6132,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2928 57),Z7024,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z669,Z3854,Z669,Z669⟩,⟨Z1483,(R (R Z4917 u14 14) u120 120),Z1483,Z1483⟩,⟨Z2368,(R (R Z6543 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 Z3137 121),Z7248,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4158 u14 14),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1622,(R Z5158 u14 14),Z1622,Z1622⟩,⟨(R Z2486 u108 108),(R Z6737 u68 68),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3264,Z7467,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3475,Z7785,(R Z139 u68 68)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4376,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1940 101),(R Z5954 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2788,(R Z6876 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z515 27),Z3694,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1368 27),Z4626,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2188,(R (R Z6208 u44 44) u108 108),Z2188,Z2188⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩,⟨⟨Z716,Z3884,Z716,Z716⟩,⟨Z1527,Z5003,Z1527,Z1527⟩,⟨Z2392,Z6594,Z2392,Z2392⟩,⟨Z3176,(R (R Z7273 u44 44) u108 108),Z3176,Z3176⟩⟩,⟨⟨(R u72 Z823 72),Z4190,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u88 Z1652 88),(R Z5264 u120 120),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2560,(R Z6759 u68 68),Z2560,Z2560⟩,⟨Z3280,Z7526,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3291,Z7534,(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4210,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5340,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2571 116),(R Z6769 u68 68),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3508,(R (R Z7800 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1134 88),Z4400,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1961 37),(R Z5970 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2801 u120 120),(R (R Z6894 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3715,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z4648,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2207,Z6254,Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z7085,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z722,Z3951,Z722,Z722⟩,⟨Z1533,(R Z5025 u120 120),Z1533,Z1533⟩,⟨Z2406,Z6606,Z2406,Z2406⟩,⟨Z3182,Z7310,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7696,(R u65 Z25 65)⟩,⟨Z920,Z4260,Z920,Z920⟩,⟨(R u36 Z1773 36),(R (R Z5477 u22 22) u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2616 u52 52),(R Z6792 u68 68),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u72 Z334 72),Z3569,(R (R Z7830 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R u88 Z1181 88),Z4464,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1999 101),(R (R (R Z6003 u44 44) u68 68) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2826,Z6950,Z2826,Z2826⟩⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨(R u27 Z1395 27),Z4684,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R (R Z6323 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7136,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4094,Z752,Z752⟩,⟨Z1549,(R Z5081 u14 14),Z1549,Z1549⟩,⟨Z2434,(R (R Z6645 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3203,Z7371,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7742,(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),(R Z5703 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z6843 u68 68),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3615,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1254,Z4510,Z1254,Z1254⟩,⟨(R u121 Z2100 121),(R (R Z6074 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7009 u44 44) u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z630,Z3826,Z630,Z630⟩,⟨(R u91 Z1429 91),Z4726,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R (R Z6507 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩,⟨⟨Z774,(R (R Z4131 u14 14) u22 22),Z774,Z774⟩,⟨(R u91 Z1585 91),(R Z5127 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,(R Z6722 u68 68),Z2465,Z2465⟩,⟨Z3245,(R (R Z7446 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,Z7770,(R u1 Z92 1)⟩,⟨(R u88 Z1016 88),(R (R Z4354 u22 22) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1902 101),(R Z5847 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,(R Z6862 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z495,Z3658,Z495,Z495⟩,⟨Z1351,Z4550,Z1351,Z1351⟩,⟨Z2160,(R (R Z6142 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2933 121),Z7045,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z702,Z3862,Z702,Z702⟩,⟨(R Z1498 u85 85),(R Z4955 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,Z6558,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7254,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z810,(R Z4168 u14 14),Z810,Z810⟩,⟨(R Z1630 u24 24),(R (R Z5174 u14 14) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u121 Z2519 121),(R Z6742 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3269,(R (R Z7473 u44 44) u108 108),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3297,Z7541,(R u1 Z10 1)⟩,⟨Z883,Z4230,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5366,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2578 116),(R Z6773 u68 68),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),Z3515,Z7805,(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1138,Z4414,Z1138,Z1138⟩,⟨(R u37 Z1971 37),(R Z5986 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2805 u120 120),(R (R Z6910 u44 44) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3722,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R Z4659 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2219 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),Z7092,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,(R Z4052 u14 14),Z728,Z728⟩,⟨Z1537,Z5041,Z1537,Z1537⟩,⟨Z2414,Z6620,Z2414,Z2414⟩,⟨Z3188,(R (R Z7346 u44 44) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R (R Z7713 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z928,Z4272,Z928,Z928⟩,⟨(R Z1813 u100 100),(R Z5493 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2626 116),(R Z6801 u68 68),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3575,Z7840,(R u88 (R u72 Z387 72) 88)⟩,⟨Z1193,Z4478,Z1193,Z1193⟩,⟨(R u36 Z2017 36),(R Z6010 u68 68),(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2832,(R (R Z6985 u44 44) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R Z589 u44 44),Z3763,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z4692,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z6364,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7142,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z759,(R Z4106 u120 120),Z759,Z759⟩,⟨Z1553,(R (R Z5090 u14 14) u22 22),Z1553,Z1553⟩,⟨Z2439,(R (R Z6650 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3207,Z7376,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R (R Z7748 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),(R Z4324 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),Z5736,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),(R Z6848 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4526,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z6082,Z2117,Z2117⟩,⟨(R u57 Z2914 57),Z7015,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z3832,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u21 Z1449 21),(R Z4904 u14 14),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6512,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u57 Z3116 57),(R (R Z7181 u44 44) u108 108),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z783,(R Z4140 u14 14),Z783,Z783⟩,⟨(R u91 Z1592 91),(R Z5136 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2476,(R Z6726 u68 68),Z2476,Z2476⟩,⟨Z3252,Z7451,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3447,(R (R Z7776 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u116 (R u88 Z1028 88) 116),(R Z4360 u22 22),(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u101 Z1933 101),Z5851,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2774 u38 38),(R (R (R Z6867 u44 44) u68 68) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z504,Z3666,Z504,Z504⟩,⟨Z1355,Z4600,Z1355,Z1355⟩,⟨(R Z2164 u108 108),Z6190,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2939 121),Z7051,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z706,Z3873,Z706,Z706⟩,⟨Z1504,(R (R Z4962 u22 22) u120 120),Z1504,Z1504⟩,⟨Z2379,Z6570,Z2379,Z2379⟩,⟨Z3166,(R (R Z7258 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z815,(R (R Z4176 u14 14) u120 120),Z815,Z815⟩,⟨(R u88 Z1640 88),(R (R Z5187 u14 14) u120 120),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2537,(R Z6749 u68 68),Z2537,Z2537⟩,⟨Z3273,Z7482,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,(R (R Z7547 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z904 u22 22),(R Z4240 u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1737 u38 38),(R Z5431 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2582 116),(R Z6778 u68 68),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z298,Z3524,Z7811,Z298⟩,⟨(R Z1146 u85 85),Z4428,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1985 101),(R Z5993 u68 68),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2810,Z6927,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z557 91),Z3743,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z4668,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6282,Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z7126,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z733,(R Z4063 u22 22),Z733,Z733⟩,⟨Z1541,(R Z5062 u14 14),Z1541,Z1541⟩,⟨Z2418,(R (R Z6630 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3195,Z7357,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3343,Z7733,(R u65 Z33 65)⟩,⟨Z932,Z4288,Z932,Z932⟩,⟨(R u36 Z1819 36),(R Z5568 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2639,(R Z6830 u68 68),Z2639,Z2639⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3589,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4490,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u72 Z2052 72),(R Z6023 u68 68),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R Z2854 u120 120),(R (R Z6994 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z603,Z3789,Z603,Z603⟩,⟨(R u27 Z1403 27),(R Z4710 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),(R (R Z6374 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7147,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z764,Z4114,Z764,Z764⟩,⟨(R u27 Z1560 27),(R (R Z5100 u14 14) u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z6678,Z2449,Z2449⟩,⟨Z3211,(R (R Z7381 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7753 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),(R Z4334 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1893 101),(R Z5749 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6853 u68 68),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z462,Z3635,Z462,Z462⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2135,Z6100,Z2135,Z2135⟩,⟨(R u57 Z2924 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z665,Z3839,Z665,Z665⟩,⟨Z1470,(R Z4912 u14 14),Z1470,Z1470⟩,⟨Z2362,Z6538,Z2362,Z2362⟩,⟨(R u57 Z3124 57),Z7205,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4148 u14 14),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1603,(R (R Z5144 u14 14) u120 120),Z1603,Z1603⟩,⟨(R Z2483 u108 108),(R Z6732 u68 68),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3260,(R (R Z7461 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3469,(R (R Z7781 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u21 Z1057 21),(R Z4368 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1937 101),(R Z5871 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6872 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z509,Z3690,Z509,Z509⟩,⟨(R u27 Z1363 27),Z4612,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,(R (R Z6205 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 Z2943 121),Z7060,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z713,Z3880,Z713,Z713⟩,⟨(R (R Z1524 u14 14) u22 22),Z4984,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2386,Z6578,Z2386,Z2386⟩,⟨Z3173,Z7267,Z3173,Z3173⟩⟩,⟨⟨Z819,(R Z4184 u14 14),Z819,Z819⟩,⟨(R u88 Z1647 88),(R Z5210 u22 22),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2551,(R Z6755 u68 68),Z2551,Z2551⟩,⟨Z3277,Z7523,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u120 120),Z7688,(R u65 Z21 65)⟩,⟨(R Z909 u22 22),Z4250,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1761 u100 100),(R Z5443 u22 22),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2586,(R Z6787 u68 68),Z2586,Z2586⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3539,(R (R Z7822 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z4446,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1995 101),(R Z5998 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2815,Z6938,Z2815,Z2815⟩⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,⟨(R u91 Z1390 91),Z4676,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z6306,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z742,Z4079,Z742,Z742⟩,⟨Z1545,(R (R Z5069 u14 14) u120 120),Z1545,Z1545⟩,⟨Z2427,(R (R Z6641 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3199,(R (R Z7363 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7738,(R u1 Z37 1)⟩,⟨Z936,(R Z4300 u120 120),Z936,Z936⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5634 u120 120),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2682 116),(R Z6837 u68 68),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4502,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u57 Z2070 57),Z6042,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2861,Z7001,Z2861,Z2861⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3816,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1424 91),(R Z4718 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z6390,Z2329,Z2329⟩,⟨(R u116 Z3089 116),(R (R Z7155 u44 44) u108 108),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z770,(R Z4124 u14 14),Z770,Z770⟩,⟨(R u27 Z1571 27),(R Z5116 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2456 u44 44),(R Z6715 u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3237,Z7403,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z7761,Z88⟩,⟨Z1003,(R Z4343 u22 22),Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R Z5798 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R Z6857 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z481 u14 14),Z3642,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1330,Z4542,Z1330,Z1330⟩,⟨(R Z2141 u44 44),Z6134,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2929 57),Z7025,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z670,Z3858,Z670,Z670⟩,⟨Z1489,(R Z4919 u14 14),Z1489,Z1489⟩,⟨Z2369,(R (R Z6544 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u121 Z3138 121),Z7249,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4162 u14 14),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1625,(R (R Z5161 u14 14) u120 120),Z1625,Z1625⟩,⟨(R Z2487 u108 108),(R Z6738 u68 68),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3265,(R (R Z7468 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3489,Z7788,(R u36 Z161 36)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4378,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),(R Z5958 u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,(R Z6877 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z518 27),Z3696,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1369 27),Z4628,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2193 u44 44),Z6210,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),Z7072,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,Z3885,Z717,Z717⟩,⟨Z1529,(R Z5008 u120 120),Z1529,Z1529⟩,⟨Z2398,(R (R Z6601 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3178,(R (R Z7275 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z826,Z4192,Z826,Z826⟩,⟨Z1655,(R Z5294 u120 120),Z1655,Z1655⟩,⟨Z2561,(R Z6761 u68 68),Z2561,Z2561⟩,⟨Z3281,Z7528,Z3281,Z3281⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3293,Z7538,(R u1 Z6 1)⟩,⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5341,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2573,(R Z6770 u68 68),Z2573,Z2573⟩⟩,⟨⟨Z247,Z3509,(R (R Z7801 u44 44) u108 108),Z247⟩,⟨(R u88 Z1135 88),Z4404,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1962 37),(R Z5973 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2802 u120 120),Z6896,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z534,Z3716,Z534,Z534⟩,⟨(R u91 Z1378 91),Z4650,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2211,Z6257,Z2211,Z2211⟩,⟨(R u57 Z2952 57),Z7086,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z723,(R Z3959 u120 120),Z723,Z723⟩,⟨Z1534,Z5027,Z1534,Z1534⟩,⟨Z2407,Z6609,Z2407,Z2407⟩,⟨Z3184,Z7312,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,(R (R Z7698 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z922,Z4264,Z922,Z922⟩,⟨Z1791,(R (R Z5490 u22 22) u120 120),Z1791,Z1791⟩,⟨(R Z2618 u52 52),(R Z6796 u68 68),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z335 72),Z3570,(R (R Z7831 u44 44) u108 108),(R u72 Z335 72)⟩,⟨(R u88 Z1182 88),Z4468,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z2000 101),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2827,Z6951,Z2827,Z2827⟩⟩,⟨⟨Z582,Z3757,Z582,Z582⟩,⟨(R u27 Z1396 27),Z4686,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),(R (R Z6324 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7138 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z753,Z4095,Z753,Z753⟩,⟨Z1550,(R (R Z5084 u14 14) u120 120),Z1550,Z1550⟩,⟨Z2435,(R (R Z6646 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3204,Z7372,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,Z7743,(R u1 Z42 1)⟩,⟨(R u27 Z947 27),(R Z4314 u22 22),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1883 37),(R Z5721 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6845 u68 68),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4512,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6075 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7010,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z634,Z3828,Z634,Z634⟩,⟨(R u91 Z1430 91),Z4728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),(R (R Z6508 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z775,(R (R Z4132 u14 14) u22 22),Z775,Z775⟩,⟨(R u91 Z1586 91),(R Z5131 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2469,(R Z6723 u68 68),Z2469,Z2469⟩,⟨Z3246,Z7447,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,Z7771,(R u1 Z99 1)⟩,⟨(R u116 Z1019 116),(R (R Z4355 u22 22) u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1903 101),(R Z5848 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2755,(R (R (R Z6863 u44 44) u68 68) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z497,Z3661,Z497,Z497⟩,⟨Z1352,Z4552,Z1352,Z1352⟩,⟨Z2161,(R (R Z6143 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u121 Z2934 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z703,Z3864,Z703,Z703⟩,⟨(R Z1499 u85 85),(R Z4957 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,Z6561,Z2376,Z2376⟩,⟨(R u121 Z3150 121),Z7255,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4172 u14 14),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1631 u24 24),(R Z5175 u14 14),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u121 Z2525 121),(R Z6743 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3270,Z7474,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,Z7543,(R u1 Z11 1)⟩,⟨Z885,Z4232,Z885,Z885⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5386 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2579 116),(R Z6774 u68 68),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),Z3517,Z7806,(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨Z1139,Z4416,Z1139,Z1139⟩,⟨(R u37 Z1972 37),(R Z5988 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R Z4660 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2220 u108 108),(R (R Z6267 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),Z7118,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,Z4054,Z729,Z729⟩,⟨Z1538,(R Z5053 u120 120),Z1538,Z1538⟩,⟨Z2415,Z6621,Z2415,Z2415⟩,⟨Z3192,Z7353,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R (R Z7715 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z929,Z4280,Z929,Z929⟩,⟨(R Z1814 u100 100),(R (R Z5503 u22 22) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2627 116),(R Z6803 u68 68),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3577,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1194,Z4480,Z1194,Z1194⟩,⟨(R u36 Z2028 36),(R Z6018 u68 68),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2843,Z6990,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u44 44),Z3773,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),(R Z4696 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z6366,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7144,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z760,(R Z4107 u120 120),Z760,Z760⟩,⟨(R u27 Z1554 27),(R (R Z5091 u14 14) u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,(R (R Z6651 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3208,(R (R Z7377 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R (R Z7749 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),(R Z4326 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),Z5737,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2708 37),(R (R (R Z6849 u44 44) u68 68) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4527,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,Z6084,Z2122,Z2122⟩,⟨(R u57 Z2915 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z3833,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u21 Z1455 21),(R (R Z4906 u14 14) u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6514,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u57 Z3117 57),Z7192,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z784,(R Z4142 u14 14),Z784,Z784⟩,⟨(R u91 Z1596 91),(R Z5139 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,(R Z6728 u68 68),Z2477,Z2477⟩,⟨Z3257,Z7452,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z113,Z3449,(R (R Z7777 u44 44) u108 108),Z113⟩,⟨(R u116 Z1030 116),(R Z4362 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1934 101),Z5852,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6868 u44 44) u68 68) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z506,Z3668,Z506,Z506⟩,⟨Z1356,Z4604,Z1356,Z1356⟩,⟨(R Z2165 u108 108),Z6194,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2940 121),Z7053,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,Z3874,Z707,Z707⟩,⟨Z1507,(R Z4963 u22 22),Z1507,Z1507⟩,⟨Z2380,Z6572,Z2380,Z2380⟩,⟨Z3167,Z7260,Z3167,Z3167⟩⟩,⟨⟨Z816,(R Z4178 u14 14),Z816,Z816⟩,⟨(R u88 Z1641 88),(R (R Z5188 u14 14) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2541,(R Z6750 u68 68),Z2541,Z2541⟩,⟨Z3274,Z7512,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3311 u120 120),(R (R Z7549 u44 44) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z905 u22 22),Z4244,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1755,(R Z5432 u22 22),Z1755,Z1755⟩,⟨(R u116 Z2583 116),(R Z6782 u68 68),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z300,Z3525,(R (R Z7818 u44 44) u108 108),Z300⟩,⟨Z1148,Z4436,Z1148,Z1148⟩,⟨(R u101 Z1986 101),(R Z5994 u68 68),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2811,Z6930,Z2811,Z2811⟩⟩,⟨⟨Z560,Z3745,Z560,Z560⟩,⟨(R u91 Z1387 91),Z4670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z6286,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7127,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z735,Z4066,Z735,Z735⟩,⟨Z1542,(R Z5064 u14 14),Z1542,Z1542⟩,⟨Z2420,(R (R Z6631 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3196,Z7359,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z7734 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z933,Z4290,Z933,Z933⟩,⟨(R u36 Z1822 36),Z5571,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2646,(R (R (R Z6832 u44 44) u68 68) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3591,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4492,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z2058 u100 100) u120 120),(R Z6026 u68 68),(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨(R Z2855 u120 120),Z6996,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3810,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1421 91),(R Z4712 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R Z6375 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3074 u52 52),Z7150,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z765,Z4115,Z765,Z765⟩,⟨(R u27 Z1564 27),(R Z5108 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,Z6682,Z2450,Z2450⟩,⟨Z3219,(R (R Z7382 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z7754,(R u65 Z70 65)⟩,⟨Z985,(R Z4336 u22 22),Z985,Z985⟩,⟨(R u101 Z1894 101),Z5750,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6854 u68 68),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z469,Z3637,Z469,Z469⟩,⟨Z1307,Z4536,Z1307,Z1307⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u57 Z2925 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z666,Z3840,Z666,Z666⟩,⟨Z1476,(R Z4914 u14 14),Z1476,Z1476⟩,⟨Z2366,Z6540,Z2366,Z2366⟩,⟨(R u121 Z3132 121),Z7238,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4154 u14 14),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1606,(R Z5146 u14 14),Z1606,Z1606⟩,⟨(R Z2484 u108 108),(R Z6733 u68 68),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3262,Z7462,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3470,Z7782,(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4372,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1938 101),Z5872,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2784,(R Z6873 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z510,Z3691,Z510,Z510⟩,⟨(R u27 Z1365 27),Z4616,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2169 u108 108),(R (R Z6206 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z714,Z3881,Z714,Z714⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z4987 u120 120),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2388,Z6584,Z2388,Z2388⟩,⟨Z3174,Z7270,Z3174,Z3174⟩⟩,⟨⟨(R u72 Z820 72),(R Z4186 u14 14),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1648,(R Z5221 u22 22),Z1648,Z1648⟩,⟨Z2558,(R (R (R Z6757 u44 44) u68 68) u108 108),Z2558,Z2558⟩,⟨Z3278,(R (R Z7524 u44 44) u108 108),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u120 120),(R (R Z7690 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z914,(R Z4254 u22 22),Z914,Z914⟩,⟨(R Z1762 u100 100),(R Z5452 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2587,(R Z6788 u68 68),Z2587,Z2587⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3564,(R (R Z7824 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z4448,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1996 101),(R Z6000 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2816,(R (R Z6939 u44 44) u108 108),Z2816,Z2816⟩⟩,⟨⟨Z570,Z3750,Z570,Z570⟩,⟨(R u91 Z1392 91),(R Z4678 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2287 37),Z6317,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2980 121),Z7132,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z747,Z4080,Z747,Z747⟩,⟨Z1546,(R Z5072 u14 14),Z1546,Z1546⟩,⟨Z2429,(R (R Z6642 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3200,Z7364,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,Z7739,(R u1 Z38 1)⟩,⟨(R u27 Z938 27),Z4304,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5648 u120 120),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u116 Z2688 116),(R Z6839 u68 68),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3603,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4504,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u57 Z2083 57),Z6046,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2862,(R (R Z7002 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3817,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1426 91),(R Z4720 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2330,Z6393,Z2330,Z2330⟩,⟨(R u116 Z3093 116),(R (R Z7156 u44 44) u108 108),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z771,(R Z4126 u14 14),Z771,Z771⟩,⟨(R u27 Z1572 27),(R Z5120 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2460 u44 44),(R Z6716 u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3239,(R (R Z7404 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z7766,(R u1 Z89 1)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4344 u22 22),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1898 101),(R Z5812 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R Z6858 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z482 u14 14),Z3652,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1344,Z4544,Z1344,Z1344⟩,⟨Z2148,Z6138,Z2148,Z2148⟩,⟨(R u121 Z2930 121),Z7029,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z698,Z3859,Z698,Z698⟩,⟨(R Z1494 u85 85),(R Z4920 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2370,Z6546,Z2370,Z2370⟩,⟨(R u121 Z3142 121),(R (R Z7250 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,(R Z4163 u14 14),Z806,Z806⟩,⟨(R Z1627 u24 24),(R Z5165 u14 14),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u57 Z2490 57),(R Z6739 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,(R (R Z7469 u44 44) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3491,Z7789,(R Z162 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4380,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1957,(R Z5962 u68 68),Z1957,Z1957⟩,⟨Z2797,(R Z6881 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z520 27),Z3707,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1371 27),Z4632,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2194 u44 44),Z6214,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2948 57),Z7074,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z718,Z3886,Z718,Z718⟩,⟨Z1530,Z5010,Z1530,Z1530⟩,⟨Z2401,(R (R Z6602 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3179,(R (R Z7276 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z830,(R Z4194 u22 22),Z830,Z830⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R Z2563 u52 52),(R Z6762 u68 68),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3282,Z7529,Z3282,Z3282⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3294,(R (R Z7539 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),Z4222,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5350,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2574,(R Z6771 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3510,(R (R Z7802 u44 44) u108 108),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u88 Z1136 88),(R Z4408 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1969 37),(R Z5974 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2803 u120 120),Z6899,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z4652,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2214,Z6261,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z7087,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,(R Z4050 u14 14),Z724,Z724⟩,⟨Z1535,(R Z5038 u120 120),Z1535,Z1535⟩,⟨Z2409,Z6610,Z2409,Z2409⟩,⟨Z3186,(R (R Z7313 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R (R Z7705 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z924,Z4266,Z924,Z924⟩,⟨Z1811,(R Z5491 u22 22),Z1811,Z1811⟩,⟨(R u116 Z2621 116),(R Z6797 u68 68),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z352,Z3572,(R (R Z7832 u44 44) u108 108),Z352⟩,⟨(R u88 Z1183 88),Z4470,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2011,(R Z6006 u68 68),Z2011,Z2011⟩,⟨Z2829,(R (R Z6952 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R Z587 u44 44),Z3760,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1397 27),Z4688,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,Z6325,Z2299,Z2299⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7139,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4098,Z754,Z754⟩,⟨Z1551,(R (R Z5088 u14 14) u22 22),Z1551,Z1551⟩,⟨Z2437,(R (R Z6647 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3205,Z7374,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3386,Z7745,(R u1 Z43 1)⟩,⟨(R u27 Z953 27),(R Z4320 u22 22),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1885 37),(R Z5734 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z6846 u68 68),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3617,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4520,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6076 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7011,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z637,Z3829,Z637,Z637⟩,⟨Z1446,Z4730,Z1446,Z1446⟩,⟨(R (R Z2351 u14 14) u38 38),Z6509,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3111 57),Z7171,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z776,(R Z4134 u14 14),Z776,Z776⟩,⟨(R u91 Z1590 91),(R Z5132 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2471,(R (R (R Z6724 u44 44) u68 68) u108 108),Z2471,Z2471⟩,⟨Z3247,Z7448,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3445,Z7773,(R u1 Z100 1)⟩,⟨(R u116 (R u88 Z1022 88) 116),(R (R Z4356 u22 22) u120 120),(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1904 101),(R Z5849 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2758,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z498,Z3663,Z498,Z498⟩,⟨Z1353,Z4596,Z1353,Z1353⟩,⟨Z2162,(R (R Z6144 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2935 121),Z7048,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,Z3866,Z704,Z704⟩,⟨Z1500,(R Z4959 u22 22),Z1500,Z1500⟩,⟨Z2377,Z6563,Z2377,Z2377⟩,⟨Z3155,Z7256,Z3155,Z3155⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4174 u14 14) u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1632 u24 24),(R Z5177 u14 14),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u121 Z2529 121),(R Z6745 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7478,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3302,Z7545,(R u1 Z15 1)⟩,⟨Z892,Z4236,Z892,Z892⟩,⟨Z1712,(R Z5399 u120 120),Z1712,Z1712⟩,⟨(R u116 Z2580 116),(R Z6776 u68 68),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3519,Z7807,(R u72 Z287 72)⟩,⟨Z1140,Z4418,Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z5990 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2807,Z6924,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z554 91),Z3739,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z4662,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2221 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),Z7119,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z731,Z4058,Z731,Z731⟩,⟨Z1539,(R (R Z5058 u14 14) u22 22),Z1539,Z1539⟩,⟨Z2416,Z6622,Z2416,Z2416⟩,⟨Z3193,Z7354,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R (R Z7716 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z930,Z4284,Z930,Z930⟩,⟨(R Z1815 u100 100),(R (R Z5505 u22 22) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2630 116),(R Z6804 u68 68),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3578,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R Z1200 u85 85),Z4486,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6021 u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2850,Z6992,Z2850,Z2850⟩⟩,⟨⟨(R Z591 u44 44),Z3776,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1401 27),Z4704,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z6370,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7145 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z761,(R Z4108 u120 120),Z761,Z761⟩,⟨(R u27 Z1558 27),(R (R Z5095 u14 14) u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2444,Z6654,Z2444,Z2444⟩,⟨Z3209,(R (R Z7378 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R (R Z7751 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R Z4327 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),(R Z5747 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6850 u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z455,Z3632,Z455,Z455⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4528,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2126,Z6094,Z2126,Z2126⟩,⟨(R u57 Z2918 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z3835,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u21 Z1461 21),(R Z4908 u14 14),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2356,Z6525,Z2356,Z2356⟩,⟨(R u57 Z3118 57),Z7194,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z787,(R Z4144 u14 14),Z787,Z787⟩,⟨(R u91 Z1597 91),(R Z5141 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2481,(R Z6729 u68 68),Z2481,Z2481⟩,⟨Z3258,Z7453,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R (R Z7779 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u116 (R u88 Z1033 88) 116),(R Z4364 u22 22),(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1935 101),(R Z5869 u120 120),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6869 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,⟨Z1357,(R Z4607 u120 120),Z1357,Z1357⟩,⟨(R Z2166 u108 108),Z6198,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,⟨Z1513,(R Z4964 u22 22),Z1513,Z1513⟩,⟨Z2381,(R (R Z6574 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3170,(R (R Z7265 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨(R u72 Z817 72),(R Z4180 u14 14),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u88 Z1643 88),(R (R Z5189 u14 14) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2547,(R Z6753 u68 68),Z2547,Z2547⟩,⟨Z3275,(R (R Z7515 u44 44) u108 108),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3312 u120 120),(R (R Z7550 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z906 u22 22),Z4246,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1759 u100 100),(R Z5437 u22 22),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2584,(R Z6783 u68 68),Z2584,Z2584⟩⟩,⟨⟨Z320,Z3536,(R (R Z7820 u44 44) u108 108),Z320⟩,⟨(R u21 Z1160 21),Z4442,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1987 101),(R Z5995 u68 68),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2813,Z6936,Z2813,Z2813⟩⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,⟨(R u91 Z1388 91),Z4671,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z6288,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2977 121),Z7128,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z738,Z4074,Z738,Z738⟩,⟨Z1543,(R Z5065 u14 14),Z1543,Z1543⟩,⟨Z2421,(R (R Z6634 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3197,Z7360,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7735,Z35⟩,⟨Z934,Z4292,Z934,Z934⟩,⟨(R u36 Z1825 36),(R Z5594 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2675 116),(R Z6833 u68 68),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z3593,(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4498 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2064,Z6030,Z2064,Z2064⟩,⟨(R Z2856 u120 120),Z6998,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3811,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1422 91),(R Z4714 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6378,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7152 u44 44) u108 108),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z766,Z4116,Z766,Z766⟩,⟨(R u27 Z1566 27),(R Z5113 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,Z6702,Z2451,Z2451⟩,⟨Z3233,Z7390,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3425,Z7756,(R u65 Z71 65)⟩,⟨Z989,(R Z4338 u22 22),Z989,Z989⟩,⟨(R u101 Z1895 101),Z5751,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R Z6855 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z475,Z3639,Z475,Z475⟩,⟨Z1324,(R Z4538 u120 120),Z1324,Z1324⟩,⟨(R Z2138 u44 44),Z6130,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2926 57),Z7022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z668,Z3841,Z668,Z668⟩,⟨Z1477,(R Z4915 u14 14),Z1477,Z1477⟩,⟨Z2367,(R (R Z6542 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u121 Z3136 121),(R (R Z7241 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4156 u14 14),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1618,(R Z5147 u14 14),Z1618,Z1618⟩,⟨Z2485,(R Z6734 u68 68),Z2485,Z2485⟩,⟨Z3263,Z7463,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3472,Z7784,(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4374,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1939 101),(R Z5875 u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2786,(R Z6875 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z511,Z3692,Z511,Z511⟩,⟨(R u27 Z1367 27),Z4620,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2170,(R (R Z6207 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7065,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z715,Z3883,Z715,Z715⟩,⟨(R (R Z1526 u14 14) u22 22),Z4995,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2389,Z6590,Z2389,Z2389⟩,⟨Z3175,(R (R Z7272 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u72 Z821 72),(R Z4188 u14 14),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u88 Z1650 88),Z5261,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2559,(R Z6758 u68 68),Z2559,Z2559⟩,⟨Z3279,Z7525,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7691,(R u65 Z23 65)⟩,⟨Z916,(R Z4256 u22 22),Z916,Z916⟩,⟨Z1763,(R Z5457 u22 22),Z1763,Z1763⟩,⟨Z2592,(R Z6790 u68 68),Z2592,Z2592⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3566,(R (R Z7825 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1173 u24 24),(R Z4456 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1997 101),(R (R (R Z6001 u44 44) u68 68) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2821,Z6941,Z2821,Z2821⟩⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,⟨(R u91 Z1393 91),(R Z4680 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),(R (R Z6321 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2981 121),Z7134,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z750,Z4086,Z750,Z750⟩,⟨Z1547,(R (R Z5073 u14 14) u22 22),Z1547,Z1547⟩,⟨Z2430,(R (R Z6643 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3201,Z7365,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z7740,(R u1 Z39 1)⟩,⟨(R u27 Z941 27),Z4306,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),(R Z5676 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R Z6840 u68 68),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3613,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4506,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u121 Z2093 121),Z6066,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,Z7003,Z2867,Z2867⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3823,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1427 91),Z4722,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,Z6494,Z2332,Z2332⟩,⟨(R u116 Z3096 116),(R (R Z7157 u44 44) u108 108),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z772,(R Z4128 u14 14),Z772,Z772⟩,⟨(R u91 Z1580 91),(R Z5121 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2463,(R Z6717 u68 68),Z2463,Z2463⟩,⟨Z3240,(R (R Z7437 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3436,Z7768,(R u1 Z90 1)⟩,⟨(R Z1013 u52 52),(R Z4346 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1899 101),(R Z5819 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R Z6860 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z484 u14 14),Z3654,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1347,Z4546,Z1347,Z1347⟩,⟨Z2150,Z6139,Z2150,Z2150⟩,⟨(R u121 Z2931 121),Z7043,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z700,Z3860,Z700,Z700⟩,⟨(R Z1495 u85 85),(R Z4933 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z6550,Z2371,Z2371⟩,⟨(R u121 Z3143 121),Z7251,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4164 u14 14),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1628 u24 24),(R (R Z5168 u14 14) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2511,(R Z6740 u68 68),Z2511,Z2511⟩,⟨Z3267,(R (R Z7471 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3495,(R (R Z7797 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1132 88),Z4388,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1959 37),(R Z5966 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2798,Z6891,Z2798,Z2798⟩⟩,⟨⟨(R u27 Z522 27),Z3708,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),(R Z4636 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2195 u44 44),Z6226,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7075 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z719,(R Z3903 u14 14),Z719,Z719⟩,⟨Z1531,Z5022,Z1531,Z1531⟩,⟨Z2403,(R (R Z6603 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3180,(R (R Z7277 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4198,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5309 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2568 116),(R Z6765 u68 68),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3283,Z7530,Z3283,Z3283⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38169 ok38169)
