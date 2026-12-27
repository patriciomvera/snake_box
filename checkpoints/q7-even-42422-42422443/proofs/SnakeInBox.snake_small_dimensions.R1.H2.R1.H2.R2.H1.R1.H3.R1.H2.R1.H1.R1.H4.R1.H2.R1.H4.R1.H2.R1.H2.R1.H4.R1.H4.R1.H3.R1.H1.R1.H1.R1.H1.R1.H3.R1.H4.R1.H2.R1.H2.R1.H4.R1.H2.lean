import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s26162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837756401438113822) (lf 57349) (lf 57349)) (node (lf 15906349229) (lf 1035953272043389028) (lf 15906349229) (lf 15906349229)) (node (lf 8120967253) (lf 8117459182130410602508) (lf 8120967253) (lf 8120967253)) (lf 17114816747)) (node (node (lf 148439304486918) (lf 123158725681248) (lf 148439304486918) (lf 148439304486918)) (node (lf 3825639465) (lf 1071933685114978316) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 8117459208518689669180) (lf 70925010329693) (lf 70925010329693)) (lf 8658067521)) (node (node (lf 8043618172539877081226) (lf 109963243552820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 1112510067527876678) (lf 4362592303) (lf 4362592303)) (node (lf 136904835899593) (lf 8781713137456840015942) (lf 136904835899593) (lf 136904835899593)) (lf 3408183)) (node (node (lf 15369314467) (lf 9372062967922403770396) (lf 15369314467) (lf 15369314467)) (node (lf 1679555) (lf 8707709954294892953608) (lf 1679555) (lf 1679555)) (lf 1007733) (lf 3408249))) (node (node (node (lf 1597579) (lf 1144021519011135528) (lf 1597579) (lf 1597579)) (node (lf 12953428137) (lf 806221308240166920) (lf 12953428137) (lf 12953428137)) (node (lf 14967070875) (lf 9445723834631716569100) (lf 14967070875) (lf 14967070875)) (lf 139105067180253)) (node (node (lf 12147990675) (lf 1144030866671910996) (lf 12147990675) (lf 12147990675)) (node (lf 4094124059) (lf 103359462211635) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 9445732868219250393148) (lf 15369789603) (lf 15369789603)) (lf 1157564759124410560)) (node (node (lf 1810589) (lf 1144037460319125600) (lf 1810589) (lf 1810589)) (node (lf 1581121) (lf 140746079264848) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 8560289170271767347292) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 11342766215) (lf 8264952087519248678956) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 8781541966586139164680) (lf 15906480269) (lf 15906480269)) (lf 1728691) (lf 3539327))) (node (node (node (lf 13356032135) (lf 878307492533633076) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 1062947927477813256) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 8781496940485470027802) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 10671562903) (lf 1035953271707844708) (lf 10671562903) (lf 10671562903)) (node (lf 33539064438813) (lf 1153024870713393212) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 127550328799300) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 14966841503) (lf 6862945485923151052828) (lf 14966841503) (lf 14966841503)) (node (lf 581699) (lf 1112518865902731368) (lf 581699) (lf 581699)) (lf 130307497500845) (lf 3260753)) (node (node (lf 11342766217) (lf 7084387492795500675124) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580942) (lf 9445732839631948070920) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845) (lf 878307490654584856))) (node (node (node (lf 1155211) (lf 109964048818240) (lf 1155211) (lf 1155211)) (node (lf 516135) (lf 76973800554508) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 8707854079378573721626) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230)) (node (node (lf 1515673) (lf 109961632940060) (lf 1515673) (lf 1515673)) (node (lf 139101174472891) (lf 129749620391987) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870067985174806694) (lf 1071986461069115460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235)) (node (node (lf 12953264273) (lf 9150422815860589019164) (lf 12953264273) (lf 12953264273)) (node (lf 8486430125394151096454) (lf 8707493781512778776584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712696983726) (lf 3359079)) (node (node (lf 1342130966160048162) (lf 8265096213702441074752) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 134155184283858) (lf 7305757406889440149516) (lf 134155184283858) (lf 134155184283858)) (lf 141303956283625) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 878304193193394216) (lf 155655) (lf 155655)) (node (lf 516143) (lf 8265105231896812109908) (lf 516143) (lf 516143)) (node (lf 1794139) (lf 8781541968785162420236) (lf 1794139) (lf 1794139)) (lf 70926889492573)) (node (node (lf 9731940489) (lf 136352864755832) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 1152998479011700748) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 999902477678149692) (lf 6510321745) (lf 6510321745)) (lf 70926620958785)) (node (node (lf 51131384569883) (lf 1116994971833925690) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 120952453726259) (lf 8523341871) (lf 8523341871)) (node (lf 1117020816129425608) (lf 1071977664975962192) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277117)) (node (node (lf 15369347241) (lf 900814494748737576) (lf 15369347241) (lf 15369347241)) (node (lf 1695939) (lf 74772159954952) (lf 1695939) (lf 1695939)) (lf 2023669) (lf 3539321))) (node (node (node (lf 873787397950750854) (lf 109962706640940) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 864786797510852752) (lf 1112473779482869768) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 53332555817045) (lf 9445732841830971326476) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719069)) (node (node (lf 14295670937) (lf 1117010368419266646) (lf 14295670937) (lf 14295670937)) (node (lf 1126004373065261234) (lf 990895280101228604) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 8781713131959281877052) (lf 59930162520133) (lf 59930162520133)) (lf 3162371)) (node (node (lf 14832345229) (lf 1135043455203901560) (lf 14832345229) (lf 14832345229)) (node (lf 1441222253865320504) (lf 1112516666074136668) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742821) (lf 8781695135152958406748) (lf 7315742821) (lf 7315742821)) (lf 3227975)) (node (node (lf 11745419399) (lf 9297996777246626889772) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 1044909887320621064) (lf 6376005711) (lf 6376005711)) (lf 8121131093) (lf 107213659177000))) (node (node (node (lf 1188972292462395396) (lf 878307492936286266) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716799950966136882) (lf 1153019920025387016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8265136760400524181660) (lf 990876586591420442) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634747966)) (node (node (lf 14429642899) (lf 1135032463510175844) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 135802974158916) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 999920069864292420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453)) (node (node (lf 15100797085) (lf 9150341751067296202780) (lf 15100797085) (lf 15100797085)) (node (lf 1459221260487139394) (lf 1071986461069115443) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1067481769849749676) (lf 3244381)) (node (node (lf 1908905) (lf 1035937877538422836) (lf 1908905) (lf 1908905)) (node (lf 14430150867) (lf 9445795890026731372552) (lf 14430150867) (lf 14430150867)) (lf 16443416757) (lf 963877532842246168))) (node (node (node (lf 147337511018500) (lf 1008911878976176192) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515687) (lf 990868891822161932) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 9445777885523826507802) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841401)) (node (node (lf 32437673631771) (lf 1116978479159509020) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472885) (lf 130849266237491) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121032807) (lf 999907975236288582) (lf 8121032807) (lf 8121032807)) (lf 3408169)) (node (node (lf 864778000343957648) (lf 1008916278163537948) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13490503816) (lf 693629113969360904) (lf 13490503816) (lf 13490503816)) (lf 7449976937) (lf 3309933)) (node (node (lf 1417261) (lf 9371954901322555981888) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 8560136003903971360780) (lf 118211661586583) (lf 118211661586583)) (lf 9445854497302812360888) (lf 954848892238331932)))) (node (node (node (node (lf 548899) (lf 954870334661230632) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 9298276029010826690656) (lf 16040583343) (lf 16040583343)) (node (lf 6376087579) (lf 1044912086343876620) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 963886881576763476) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 84670381850650) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 1153024867290447932) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002305)) (node (node (lf 12684861595) (lf 1144019868133081152) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 135805256138832) (lf 17114341567) (lf 17114341567)) (node (lf 1117020815994978472) (lf 1071978764487606352) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408193)) (node (node (lf 125355869667490) (lf 1035937876733116456) (lf 125355869667490) (lf 125355869667490)) (node (lf 1794243) (lf 1062924286098440200) (lf 1794243) (lf 1794243)) (lf 2007219) (lf 3416479))) (node (node (node (lf 1105927) (lf 1135001673426501676) (lf 1105927) (lf 1105927)) (node (lf 105564794585232) (lf 891787497708085256) (lf 105564794585232) (lf 105564794585232)) (node (lf 68725987057693) (lf 8781713105571002810380) (lf 68725987057693) (lf 68725987057693)) (lf 141304224522429)) (node (node (lf 116560313385106) (lf 1026943873429831776) (lf 116560313385106) (lf 116560313385106)) (node (lf 1548349) (lf 1044938479656304700) (lf 1548349) (lf 1548349)) (node (lf 13134568226422340206660) (lf 990900775847247940) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3318163)) (node (node (lf 52228882915351) (lf 1117002668952191000) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559225) (lf 1153042459476590643) (lf 12953559225) (lf 12953559225)) (node (lf 8389501029) (lf 8781713150650979549278) (lf 8389501029) (lf 8389501029)) (lf 3195211)) (node (node (lf 1384489) (lf 954873083708735532) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8191345235418162102280) (lf 7449731143) (lf 7449731143)) (lf 8389566517) (lf 107215269789760))) (node (node (node (lf 110511187435657) (lf 1008913531397734458) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515701) (lf 1112492471449255948) (lf 1515701) (lf 1515701)) (node (lf 9298167940976408625308) (lf 1153006175592677402) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 1135033563021803622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 16576544836) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777063) (lf 1153042459476590660) (lf 131407277777063) (lf 131407277777063)) (lf 3244303)) (node (node (lf 12953313425) (lf 900814493943431196) (lf 12953313425) (lf 12953313425)) (node (lf 12027736550504854511682) (lf 5682227753418909384712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8523735143) (lf 3211615)) (node (node (lf 15637881001) (lf 9150593965840568942644) (lf 15637881001) (lf 15637881001)) (node (lf 1744981) (lf 693631313797922828) (lf 1744981) (lf 1744981)) (lf 974935) (lf 1035935126880305176))) (node (node (node (lf 774704907479523466) (lf 1035935129564659776) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466519) (lf 1044933529236733964) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 103359462277180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808609)) (node (node (lf 10404368998033204142098) (lf 1035920282936459304) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905906333) (lf 140746078847027) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258153) (lf 1153030364848586822) (lf 7047258153) (lf 7047258153)) (lf 3195179)) (node (node (lf 1008911880251703440) (lf 8265096193911231774748) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 15570903176) (lf 8707556831907562078216) (lf 15570903176) (lf 15570903176)) (lf 7449944145) (lf 3457393)) (node (node (lf 59927477723149) (lf 1008922878186094676) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108003719927611542) (lf 76971183210508) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056315) (lf 1026906486276390940)))) (node (node (node (node (lf 1335431) (lf 1026927928699289640) (lf 1335431) (lf 1335431)) (node (lf 11745468561) (lf 9372081032898448162936) (lf 11745468561) (lf 11745468561)) (node (lf 16846135515) (lf 8191345237617185357836) (lf 16846135515) (lf 16846135515)) (lf 114852675792886373586534460)) (node (node (lf 1728659) (lf 1026937276360065108) (lf 1728659) (lf 1728659)) (node (lf 16711622825) (lf 1071941381091909658) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 9445723861019995635772) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751841)) (node (node (lf 14832345243) (lf 136352864796792) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 130849266335795) (lf 12819226783) (lf 12819226783)) (node (lf 909419) (lf 1153049056546455632) (lf 909419) (lf 909419)) (lf 3178821)) (node (node (lf 3154452519) (lf 9150620980841263448104) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 8117459179931387346952) (lf 1925259) (lf 1925259)) (lf 2056403) (lf 3383707))) (node (node (node (lf 10134560903) (lf 1026916381881040942) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 98415418146824) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 7305757414586021543962) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104127525053)) (node (node (lf 2080579607) (lf 1135030264486920288) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1062952874139287612) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 1071965570347876420) (lf 15906676963) (lf 15906676963)) (lf 3178761)) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 1581241) (lf 1062971569863491678) (lf 1581241) (lf 1581241)) (node (lf 13429788191944845590572) (lf 9445804950002544263272) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667)) (node (node (lf 1333122668064743432) (lf 9298167914032467279916) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 909391) (lf 9445723832432693313544) (lf 909391) (lf 909391)) (lf 16712114405) (lf 136352529252472))) (node (node (node (lf 900803498022609030) (lf 1116999922454822970) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2007221) (lf 135799081828364) (lf 2007221) (lf 2007221)) (node (lf 53332690001951) (lf 1062934181703188506) (lf 53332690001951) (lf 53332690001951)) (lf 140204578824383)) (node (node (lf 1253527) (lf 1144050657881211000) (lf 1253527) (lf 1253527)) (node (lf 68723570745373) (lf 135804450734148) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394310) (lf 1153043558988234820) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391763)) (node (node (lf 12953297049) (lf 8264952078723155656732) (lf 12953297049) (lf 12953297049)) (node (lf 127008023060679) (lf 630578719991365640) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463) (lf 3342687)) (node (node (lf 7181033517) (lf 1008916280579457088) (lf 7181033517) (lf 7181033517)) (node (lf 7852433477) (lf 8707556834106585333772) (lf 7852433477) (lf 7852433477)) (lf 2023639) (lf 756690508633669660))) (node (node (node (lf 918828892453707914) (lf 1144021520621748288) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1368215) (lf 1062926485860220940) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 1062952873400762428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023611969)) (node (node (lf 6862900449933387776138) (lf 1008900884195442732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401632412) (lf 108857020432435) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608659657) (lf 8560289158177139441734) (lf 128108608659657) (lf 128108608659657)) (lf 3391797)) (node (node (lf 811043) (lf 9371954881531346681884) (lf 811043) (lf 811043)) (node (lf 876611) (lf 846751502105542664) (lf 876611) (lf 876611)) (lf 8657936465) (lf 3473779)) (node (node (lf 12684992653) (lf 1144031966519083094) (lf 12684992653) (lf 12684992653)) (node (lf 5839167513) (lf 1062926485121695756) (lf 5839167513) (lf 5839167513)) (lf 17114833147) (lf 1135014318951071772))))) (node (node (node (node (node (lf 155653) (lf 1026907585788018718) (lf 155653) (lf 155653)) (node (lf 15906218125) (lf 1117018065336205412) (lf 15906218125) (lf 15906218125)) (node (lf 6510256153) (lf 8191246158425383026700) (lf 6510256153) (lf 6510256153)) (lf 17114816699)) (node (node (lf 148439304617990) (lf 125357748936804) (lf 148439304617990) (lf 148439304617990)) (node (lf 8120639541) (lf 1112519959240359948) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 8560181066288524214332) (lf 6510338129) (lf 6510338129)) (lf 70926889394241)) (node (node (lf 1286173) (lf 1008905282241953844) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1112511167039520838) (lf 4362592287) (lf 4362592287)) (node (lf 136904835899561) (lf 999920069864292432) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)) (node (node (lf 12148121763) (lf 8265096195010743402526) (lf 12148121763) (lf 12148121763)) (node (lf 1794253) (lf 8781496930589865377800) (lf 1794253) (lf 1794253)) (lf 958563) (lf 3424633))) (node (node (node (lf 1335443) (lf 837764098019508268) (lf 1335443) (lf 1335443)) (node (lf 11611218065) (lf 1112466082901360648) (lf 11611218065) (lf 11611218065)) (node (lf 14698569883) (lf 8560289126291302236172) (lf 14698569883) (lf 14698569883)) (lf 139105067180221)) (node (node (lf 14295670931) (lf 1008923977362178134) (lf 14295670931) (lf 14295670931)) (node (lf 94905178124558541550665754) (lf 103366106153020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 8707908141265799938108) (lf 15504007331) (lf 15504007331)) (lf 1157564759124213952)) (node (node (lf 12684861581) (lf 1035953268285292644) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705601592) (lf 140754065293392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943843) (lf 8707863122861712195676) (lf 16040943843) (lf 16040943843)) (lf 3342661)) (node (node (lf 15503532199) (lf 9297969755648862617644) (lf 15503532199) (lf 15503532199)) (node (lf 129757137707148) (lf 9445624753240890982408) (lf 129757137707148) (lf 129757137707148)) (lf 9224480056518695862450) (lf 107212585435160))) (node (node (node (lf 891803995751907463) (lf 109964250480692) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1466531) (lf 1112518859460280328) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 9445579727140221845530) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 10268893319) (lf 1117018061242564708) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 1153057306910392380) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008067021611234) (lf 129749620490308) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195149)) (node (node (lf 999903581552459926) (lf 900812294920142876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 1071984262649856104) (lf 1630403) (lf 1630403)) (lf 139104127393965) (lf 3342673)) (node (node (lf 15637749927) (lf 9297996781644673400884) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 8707908112678497615880) (lf 5839167571) (lf 5839167571)) (lf 16980549813) (lf 109961364463640))) (node (node (node (lf 1269899) (lf 109964250579008) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 135799081926668) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 8781641055673546145818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766)) (node (node (lf 12416393353) (lf 954848892573876252) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665325) (lf 129754385449028) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 1153051255569743940) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 15100747921) (lf 8265006121918684200988) (lf 15100747921) (lf 15100747921)) (node (lf 8486466157489704943750) (lf 8781280757807751200776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1076488969238724782) (lf 3408231)) (node (node (lf 1342130966965370924) (lf 8265105220901695832128) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1761367) (lf 846753701128798220) (lf 1761367) (lf 1761367)) (lf 136905641238713) (lf 878307490923020316)))) (node (node (node (node (lf 286727) (lf 878307491728326696) (lf 286727) (lf 286727)) (node (lf 909359) (lf 9150548947436481200212) (lf 909359) (lf 909359)) (node (lf 6376104027) (lf 9445624755439914237964) (lf 6376104027) (lf 6376104027)) (lf 70926889492541)) (node (node (lf 9731940489) (lf 136352865214584) (lf 9731940489) (lf 9731940489)) (node (lf 3825541145) (lf 1153057303689166860) (lf 3825541145) (lf 3825541145)) (node (lf 8657838173) (lf 1044938474622943292) (lf 8657838173) (lf 8657838173)) (lf 8657838145)) (node (node (lf 51131384569869) (lf 109964048859200) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341855) (lf 120958292295760) (lf 8523341855) (lf 8523341855)) (node (lf 1117020816129425576) (lf 1153042459476590672) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309885)) (node (node (lf 15369412777) (lf 900818892795314216) (lf 15369412777) (lf 15369412777)) (node (lf 1794255) (lf 990866690986770440) (lf 1794255) (lf 1794255)) (lf 2056437) (lf 3187075))) (node (node (node (lf 872488965) (lf 109964250415148) (lf 872488965) (lf 872488965)) (node (lf 105564794618024) (lf 846775145363636232) (lf 105564794618024) (lf 105564794618024)) (node (lf 53332555816989) (lf 8707908114877520871436) (lf 53332555816989) (lf 53332555816989)) (lf 141304224719037)) (node (node (lf 14295670941) (lf 1135024766928781398) (lf 14295670941) (lf 14295670941)) (node (lf 9224227824150620029082) (lf 999902477677985843) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971973) (lf 9445795918614033694780) (lf 59930430971973) (lf 59930430971973)) (lf 3195139)) (node (node (lf 14832607389) (lf 1144050654458658936) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865304120) (lf 1062970465587003443) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 8389501035) (lf 9445777921807710224476) (lf 8389501035) (lf 8389501035)) (lf 3260743)) (node (node (lf 15503581351) (lf 900825490133614636) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 1062924286098538504) (lf 7449747535) (lf 7449747535)) (lf 8121131061) (lf 107213927612460))) (node (node (node (lf 1188972293469052934) (lf 109963646165050) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1387172460663054386) (lf 806229005090111500) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9298167940976811344028) (lf 1044919782925172762) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634616894)) (node (node (lf 10671546503) (lf 1144039659006836836) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 5369266227) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 1044956066809086020) (lf 131407277777123) (lf 131407277777123)) (lf 3326221)) (node (node (lf 10671562897) (lf 6641602571436743295004) (lf 10671562897) (lf 10671562897)) (node (lf 1459212463387459588) (lf 1153051258992459884) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1135037413930401964) (lf 3277149)) (node (node (lf 12416524425) (lf 1144024268595511348) (lf 12416524425) (lf 12416524425)) (node (lf 14698586323) (lf 9445804897225986129928) (lf 14698586323) (lf 14698586323)) (lf 991351) (lf 1008913529116033048))) (node (node (node (lf 147337511141389) (lf 1008913531800387648) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 1112510063635562508) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 9445795899922336022554) (lf 140202833862815) (lf 140202833862815)) (lf 8658083965)) (node (node (lf 50029859676187) (lf 1144000076923781148) (lf 50029859676187) (lf 50029859676187)) (node (lf 139101174472877) (lf 130853897093188) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274537) (lf 1044943972181082182) (lf 7047274537) (lf 7047274537)) (lf 3424553)) (node (node (lf 1008893188419813520) (lf 1117002669220626460) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 127556839325832) (lf 693629114774667272) (lf 127556839325832) (lf 127556839325832)) (lf 8657952877) (lf 3285391)) (node (node (lf 4094009357) (lf 9298276011418640646208) (lf 4094009357) (lf 4094009357)) (node (lf 122609976533143) (lf 8707709956493916209164) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284664) (lf 954870333855924252)))) (node (node (node (node (lf 9518817198302440767492) (lf 963877533915988008) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130854635823270) (lf 9372063005305799114848) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255135771) (lf 1062926485121794060) (lf 8255135771) (lf 8255135771)) (lf 114852675792889672658419772)) (node (node (lf 10109185075051814371347) (lf 1008922874092453972) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12416622745) (lf 84667764465690) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 8191345264005464424508) (lf 15101321437) (lf 15101321437)) (lf 141304358969569)) (node (node (lf 14832345243) (lf 123158725263456) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 129749620490291) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 1153043558988234832) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 125356406538402) (lf 1117002670025932840) (lf 125356406538402) (lf 125356406538402)) (node (lf 1925315) (lf 1071931485487398920) (lf 1925315) (lf 1925315)) (lf 2056439) (lf 3441021))) (node (node (node (lf 73735) (lf 1135014320024813612) (lf 73735) (lf 73735)) (node (lf 105564660367504) (lf 891811141637423112) (lf 105564660367504) (lf 105564660367504)) (node (lf 68725718556701) (lf 9445795892225754628108) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527069)) (node (node (lf 116560313417874) (lf 1117015862219309152) (lf 116560313417874) (lf 116560313417874)) (node (lf 35738222026805) (lf 1044938475629772860) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418583777348) (lf 999907975236206660) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3326211)) (node (node (lf 6375596059) (lf 1144024266716463128) (lf 6375596059) (lf 6375596059)) (node (lf 1581245) (lf 1044957166320730163) (lf 1581245) (lf 1581245)) (node (lf 7315693613) (lf 9445795937305731367006) (lf 7315693613) (lf 7315693613)) (lf 3244363)) (node (node (lf 1333122668064743462) (lf 963880282963492908) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 647239) (lf 8560280116893024223240) (lf 647239) (lf 647239)) (lf 7852564565) (lf 13422952587))) (node (node (node (lf 110512261177481) (lf 1026922978950807610) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443187381) (lf 76970377764876) (lf 16443187381) (lf 16443187381)) (node (lf 1826911) (lf 990876586591518746) (lf 1826911) (lf 1826911)) (lf 141304358887615)) (node (node (lf 1253401) (lf 1144040762276560998) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 120952453627955) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608413863) (lf 1044957166320730180) (lf 128108608413863) (lf 128108608413863)) (lf 3260687)) (node (node (lf 15100797073) (lf 9297933718055750565916) (lf 15100797073) (lf 15100797073)) (node (lf 12027664488512300269574) (lf 6936606350433440595976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449927727) (lf 3244383)) (node (node (lf 15637749897) (lf 9298167918430513791028) (lf 15637749897) (lf 15637749897)) (node (lf 5704933445) (lf 8117261023746805940236) (lf 5704933445) (lf 5704933445)) (lf 2040055) (lf 1116999920173121560))) (node (node (node (lf 918820095555379338) (lf 1116998270033264704) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564839) (lf 1112516660705427468) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 990895278289092668) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023808577)) (node (node (lf 10404369013426501156891) (lf 1116985076229275688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7084401006900703232156) (lf 140749501890628) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66527500738601) (lf 8560280150977884684358) (lf 66527500738601) (lf 66527500738601)) (lf 3244331)) (node (node (lf 1008911880117485712) (lf 8265105201110486532124) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 745551) (lf 8781343808202534502408) (lf 745551) (lf 745551)) (lf 8657952849) (lf 3482023)) (node (node (lf 1548461) (lf 1144030867007455316) (lf 1548461) (lf 1548461)) (node (lf 1108007568553853078) (lf 990868890010025996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523849851) (lf 1116978478823964700)))) (node (node (node (node (lf 1597575) (lf 1035935127954047016) (lf 1597575) (lf 1597575)) (node (lf 12953444521) (lf 135802974158899) (lf 12953444521) (lf 12953444521)) (node (lf 14832853147) (lf 8560280119092047478796) (lf 14832853147) (lf 14832853147)) (lf 141304224768237)) (node (node (lf 10403111059) (lf 1035944475614822484) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 103366106054716) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 8560289152679581302844) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 121508719730843) (lf 138551888052348) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 130853897093200) (lf 17114325167) (lf 17114325167)) (node (lf 1007723) (lf 1071986461069115472) (lf 1007723) (lf 1007723)) (lf 3195205)) (node (node (lf 6912548903) (lf 6862999537914772619308) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478226382986) (lf 8191246156226359771144) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056371) (lf 3408255))) (node (node (node (lf 11208302727) (lf 1116999921649516590) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 135798813491208) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 846761397710192666) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131228)) (node (node (lf 5838675991) (lf 1144037459983581280) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 1112518862949941308) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081112293) (lf 1153030364848504900) (lf 134706081112293) (lf 134706081112293)) (lf 3211529)) (node (node (lf 12819095707) (lf 8265105198911463276568) (lf 12819095707) (lf 12819095707)) (node (lf 17248559289) (lf 1071978764487606323) (lf 17248559289) (lf 17248559289)) (node (lf 139104127639781) (lf 9445804952201567518828) (lf 139104127639781) (lf 139104127639781)) (lf 3178833)) (node (node (lf 1384615) (lf 9371954890327439704108) (lf 1384615) (lf 1384615)) (node (lf 14966972615) (lf 8560289124092278980616) (lf 14966972615) (lf 14966972615)) (lf 16712114389) (lf 138551552508028))) (node (node (node (lf 900812294115631238) (lf 1135009370007896122) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 516153) (lf 1112497969007476748) (lf 516153) (lf 516153)) (node (lf 69825498701855) (lf 1071941381092147226) (lf 69825498701855) (lf 69825498701855)) (lf 140203773386943)) (node (node (lf 10268893321) (lf 1144052856904466556) (lf 10268893321) (lf 10268893321)) (node (lf 95507501207548606221221916) (lf 122057803939908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266394278) (lf 1062977062656868420) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395)) (node (node (lf 12953297041) (lf 7084387479601361141788) (lf 12953297041) (lf 12953297041)) (node (lf 127007083520135) (lf 8117197971152999383048) (lf 127007083520135) (lf 127007083520135)) (lf 131407143362735) (lf 3391845)) (node (node (lf 7181017123) (lf 1026930679088971840) (lf 7181017123) (lf 7181017123)) (node (lf 64327672045637) (lf 8781343810401557757964) (lf 64327672045637) (lf 64327672045637)) (lf 2039929) (lf 878294296783290396))) (node (node (node (lf 3154370567) (lf 116561655455828) (lf 3154370567) (lf 3154370567)) (node (lf 2023591) (lf 1112518859728715788) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 1071960072789721148) (lf 1843297) (lf 1843297)) (lf 8658067577)) (node (node (lf 8043492070650799079562) (lf 1116987275252531244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298010295745849426076) (lf 108863664291910) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608659625) (lf 8707863110767084290118) (lf 128108608659625) (lf 128108608659625)) (lf 3424565)) (node (node (lf 1368227) (lf 9150611967044938924060) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 8117414143935113560072) (lf 876635) (lf 876635)) (lf 8657903697) (lf 3539315)) (node (node (lf 15906349229) (lf 1117015866312949856) (lf 15906349229) (lf 15906349229)) (node (lf 8120967255) (lf 1071933684510654476) (lf 8120967255) (lf 8120967255)) (lf 16980599019) (lf 1144000076588236828))))) (node (node (node (node (node (lf 286725) (lf 1116999920575774750) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1117019164847833190) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 8560181039900245147660) (lf 8120868889) (lf 8120868889)) (lf 16846250171)) (node (node (lf 148439304618014) (lf 126457260105830) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362543145) (lf 1152998479011143692) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 9445624781828193304636) (lf 8657838175) (lf 8657838175)) (lf 8658034785)) (node (node (lf 33537051025421) (lf 109963646206010) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 1153030368271532102) (lf 8523358271) (lf 8523358271)) (node (lf 128108474212521) (lf 1044956066809086032) (lf 128108474212521) (lf 128108474212521)) (lf 3391803)) (node (node (lf 15369412771) (lf 8265105202209998159902) (lf 15369412771) (lf 15369412771)) (node (lf 1925325) (lf 9445579717244617195528) (lf 1925325) (lf 1925325)) (lf 1007715) (lf 3449251))) (node (node (node (lf 1597587) (lf 878304193461829676) (lf 1597587) (lf 1597587)) (node (lf 12953428113) (lf 693629112828510216) (lf 12953428113) (lf 12953428113)) (node (lf 16846119067) (lf 8707863078881247084556) (lf 16846119067) (lf 16846119067)) (lf 139105067049149)) (node (node (lf 12147990681) (lf 1026938375871692886) (lf 12147990681) (lf 12147990681)) (node (lf 105016045559963) (lf 135802303152188) (lf 105016045559963) (lf 105016045559963)) (node (lf 8634112179769926238370) (lf 8781695117560772362300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564758855778496)) (node (node (lf 14832345229) (lf 1117018061578109028) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705601592) (lf 1044956066809086003) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846282987) (lf 9445732885811436437596) (lf 16846282987) (lf 16846282987)) (lf 3162439)) (node (node (lf 11745419427) (lf 7084387488397454164012) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 990866690986868744) (lf 1695823) (lf 1695823)) (lf 8389599349) (lf 107212853870620))) (node (node (node (lf 1122313) (lf 1026919680415924276) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 1071931485487259656) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 891797393312874522) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 14429659287) (lf 1117018065000661092) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 108856349327411) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 130849266335812) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 10671595665) (lf 8412471988117571960860) (lf 10671595665) (lf 10671595665)) (node (lf 1728707) (lf 1112519965414375528) (lf 1728707) (lf 1728707)) (lf 1135037413930598604) (lf 3178845)) (node (node (lf 1515689) (lf 8265006135112823734324) (lf 1515689) (lf 1515689)) (node (lf 6107603027) (lf 8781695088973470040072) (lf 6107603027) (lf 6107603027)) (lf 16443547861) (lf 109964250251288))) (node (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 990868890009886732) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424395685918) (lf 9445723842328297963546) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054)) (node (node (lf 12416393353) (lf 963856091828633628) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 129750358917188) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274597) (lf 1153052355081388100) (lf 7047274597) (lf 7047274597)) (lf 3440927)) (node (node (lf 15101075609) (lf 954873082634993692) (lf 15101075609) (lf 15101075609)) (node (lf 128106595147913) (lf 9445363544462503018504) (lf 128106595147913) (lf 128106595147913)) (lf 1144045712696787118) (lf 3424615)) (node (node (lf 1342130966965354530) (lf 9150593972437638709312) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376054855) (lf 8117414146134136815628) (lf 6376054855) (lf 6376054855)) (lf 141303956185273) (lf 109961632899100)))) (node (node (node (node (lf 286739) (lf 109962438205480) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 9150593983432754987092) (lf 7449468967) (lf 7449468967)) (node (lf 8255152219) (lf 990868890010124300) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 1187981) (lf 138551888470140) (lf 1187981) (lf 1187981)) (node (lf 8120639529) (lf 846761396367941658) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313297) (lf 1062952873400860732) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002361)) (node (node (lf 1286299) (lf 1116998270368809024) (lf 1286299) (lf 1286299)) (node (lf 12953575611) (lf 120954265763920) (lf 12953575611) (lf 12953575611)) (node (lf 1049465172316979368) (lf 1044957166320730192) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3350935)) (node (node (lf 15369412781) (lf 900825489865179176) (lf 15369412781) (lf 15369412781)) (node (lf 1925327) (lf 999873890375729160) (lf 1925327) (lf 1925327)) (lf 2007267) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 4630585349) (lf 4630585349)) (node (lf 95669055717520) (lf 98415418048520) (lf 95669055717520) (lf 95669055717520)) (node (lf 68725987057749) (lf 8781695091172493295628) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653533)) (node (node (lf 98966516727954) (lf 1144031966183538774) (lf 98966516727954) (lf 98966516727954)) (node (lf 1126003273486450842) (lf 999902479355985980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328745918533) (lf 9445804925813288452156) (lf 64328745918533) (lf 64328745918533)) (lf 3227907)) (node (node (lf 121508719730829) (lf 963880281621315608) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581247) (lf 1062970470351863900) (lf 1581247) (lf 1581247)) (node (lf 68726792478821) (lf 9445804943405474496604) (lf 68726792478821) (lf 68726792478821)) (lf 3342663)) (node (node (lf 15503515783) (lf 8265006130714777223212) (lf 15503515783) (lf 15503515783)) (node (lf 663631) (lf 1071931485487497224) (lf 663631) (lf 663631)) (lf 8389566565) (lf 107214061830190))) (node (node (node (lf 1188972293469052932) (lf 109964250529850) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12685090997) (lf 1112473779751305228) (lf 12685090997) (lf 12685090997)) (node (lf 9298167940976811278492) (lf 1062934181703090202) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358985967)) (node (node (lf 14429708439) (lf 1144039662764933220) (lf 14429708439) (lf 14429708439)) (node (lf 35738221912093) (lf 12013142084) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608643271) (lf 1062970465587003460) (lf 128108608643271) (lf 128108608643271)) (lf 3162383)) (node (node (lf 12953313433) (lf 6862963500321660567580) (lf 12953313433) (lf 12953313433)) (node (lf 1459221259480481796) (lf 1153052355081388083) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1135037413527748780) (lf 3342685)) (node (node (lf 15637881001) (lf 8265096207105371308084) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 693631312992616460) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 1026904287253135384))) (node (node (node (lf 1206988891270258692) (lf 1026926277485690944) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564851) (lf 999897532962947084) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 9445804907121590779930) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841345)) (node (node (lf 50031738724379) (lf 109962438246440) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472861) (lf 130849870561348) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500754985) (lf 1062958370958999622) (lf 66527500754985) (lf 66527500754985)) (lf 3457321)) (node (node (lf 1008911880251736216) (lf 1135017067730141212) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 127556839325832) (lf 8117261021547782684680) (lf 127556839325832) (lf 127556839325832)) (lf 7449976913) (lf 3375473)) (node (node (lf 7315365933) (lf 9372062987713613070400) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951430) (lf 9445579719443640451084) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1121531563521933496) (lf 963877533110681628)))) (node (node (node (node (lf 1138823) (lf 1008913530189774888) (lf 1138823) (lf 1138823)) (node (lf 11745468585) (lf 9372081019704308629600) (lf 11745468585) (lf 11745468585)) (node (lf 14967087323) (lf 1071933684510752780) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658288700)) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 135800021450778) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 8707854098070271393852) (lf 17248821471) (lf 17248821471)) (lf 141304358969537)) (node (node (lf 10537361549) (lf 125357748519012) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 129754385449040) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 1062977062656868432) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 125356406571170) (lf 8486529186987256873000) (lf 125356406571170) (lf 125356406571170)) (node (lf 1925339) (lf 1152996279988027400) (lf 1925339) (lf 1925339)) (lf 2023635) (lf 3539325))) (node (node (node (lf 4764803079) (lf 1144021519279570988) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1112497968739041288) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 9445804899425009385484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527037)) (node (node (lf 116560313417880) (lf 1117015865977405536) (lf 116560313417880) (lf 116560313417880)) (node (lf 35738222026797) (lf 1112516663926652988) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132963) (lf 1044943972181000260) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)) (node (node (lf 52231030431771) (lf 7896161310237346398232) (lf 52231030431771) (lf 52231030431771)) (node (lf 17248559293) (lf 1044957167327445086) (lf 17248559293) (lf 17248559293)) (node (lf 8389500973) (lf 9445804944504986124382) (lf 8389500973) (lf 8389500973)) (lf 3260747)) (node (node (lf 1333122667058085896) (lf 1117002670294368300) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 8707854069482969071624) (lf 7449862223) (lf 7449862223)) (lf 7852433461) (lf 13423370384))) (node (node (node (lf 110512261243017) (lf 1026927929907249210) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548469) (lf 98415686483980) (lf 1548469) (lf 1548469)) (node (lf 53332690034775) (lf 999883785980477466) (lf 53332690034775) (lf 53332690034775)) (lf 141304358756543)) (node (node (lf 1677910025) (lf 1135043458626453624) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810925) (lf 120958292295748) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143526599) (lf 1062971565098647620) (lf 131407143526599) (lf 131407143526599)) (lf 3293455)) (node (node (lf 15101075615) (lf 6862999529118679597084) (lf 15101075615) (lf 15101075615)) (node (lf 12027736546106338197510) (lf 630578719186059272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523735087) (lf 3277151)) (node (node (lf 3154485283) (lf 9298023806540972556346) (lf 3154485283) (lf 3154485283)) (node (lf 51132995625029) (lf 8191048000041778364428) (lf 51132995625029) (lf 51132995625029)) (lf 2089207) (lf 1135014318682636312))) (node (node (node (lf 918828891648401546) (lf 1116999922857476160) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564823) (lf 1062926485121556492) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 999902477678051388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658083937)) (node (node (lf 10404369013426366930962) (lf 1134999474738790440) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401697964) (lf 140746079264836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121032745) (lf 8707854103567829532742) (lf 8121032745) (lf 8121032745)) (lf 3309867)) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 876623) (lf 9445426594857286320136) (lf 876623) (lf 876623)) (lf 8657936489) (lf 3391859)) (node (node (lf 1417357) (lf 1008923977697722454) (lf 1417357) (lf 1417357)) (node (lf 6510272597) (lf 999876089398984716) (lf 6510272597) (lf 6510272597)) (lf 8389615675) (lf 1116999920441557020)))) (node (node (node (node (lf 1204363) (lf 1116999921246863400) (lf 1204363) (lf 1204363)) (node (lf 11745435793) (lf 135804450734131) (lf 11745435793) (lf 11745435793)) (node (lf 14967070931) (lf 8707854071681992327180) (lf 14967070931) (lf 14967070931)) (lf 141304224768221)) (node (node (lf 14161240211) (lf 1135023663659057236) (lf 14161240211) (lf 14161240211)) (node (lf 9150449853405299277976) (lf 135802303053884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181475939) (lf 8707863105269526151228) (lf 7181475939) (lf 7181475939)) (lf 141303956119745)) (node (node (lf 1286285) (lf 1117015862554853472) (lf 1286285) (lf 1286285)) (node (lf 17114325151) (lf 140746078945331) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 1153051255569743952) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 6912598055) (lf 7084360466799689891884) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 8560181037701221892104) (lf 15906611405) (lf 15906611405)) (lf 1859795) (lf 3441023))) (node (node (node (lf 13355786375) (lf 1135014320159031342) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 990866690986631176) (lf 417811) (lf 417811)) (node (lf 12839492374438441811996) (lf 8560136011600552755226) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345131196)) (node (node (lf 5838725143) (lf 1144037463741677664) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 1071960072789655603) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 120952453726276) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 14966579355) (lf 9150548914451132366872) (lf 14966579355) (lf 14966579355)) (node (lf 2105537) (lf 1062977062656868403) (lf 2105537) (lf 2105537)) (lf 139104127590605) (lf 3211601)) (node (node (lf 11342766217) (lf 9372062976718496792620) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 8707863076682223829000) (lf 16040714439) (lf 16040714439)) (lf 16712114357) (lf 878287699444989976))) (node (node (node (lf 900812294652502150) (lf 1135014320964337722) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 466983) (lf 76971183071244) (lf 466983) (lf 466983)) (node (lf 52232909938719) (lf 1153006175592775706) (lf 52232909938719) (lf 52232909938719)) (lf 9445881521099734106334)) (node (node (lf 10268893321) (lf 1116976280136253464) (lf 10268893321) (lf 10268893321)) (node (lf 95509714830349899919622172) (lf 127555362160708) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076843046387410583718) (lf 1071984262045827140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083)) (node (node (lf 15100780689) (lf 900822190524940316) (lf 15100780689) (lf 15100780689)) (node (lf 8486466157489772093634) (lf 8190984947447971807240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203773255855) (lf 3424613)) (node (node (lf 7181033507) (lf 1117002671636545600) (lf 7181033507) (lf 7181033507)) (node (lf 14832804051) (lf 9445426597056309575692) (lf 14832804051) (lf 14832804051)) (lf 8658034793) (lf 774704907143184412))) (node (node (node (lf 5301985311) (lf 116561655914580) (lf 5301985311) (lf 5301985311)) (node (lf 9076653869361316282518) (lf 1071933684510515212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338141) (lf 1153024867290349628) (lf 6510338141) (lf 6510338141)) (lf 70926889590849)) (node (node (lf 8043618172539944263818) (lf 1116988374764159022) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808193998979228) (lf 108859637760070) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835915977) (lf 8781650087062056714310) (lf 136904835915977) (lf 136904835915977)) (lf 3522869)) (node (node (lf 1859747) (lf 9150620974244193681436) (lf 1859747) (lf 1859747)) (node (lf 1486246157188972610) (lf 8191201120230085984264) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1657395038999380072) (lf 3252619)) (node (node (lf 15906218125) (lf 1135030264822464608) (lf 15906218125) (lf 15906218125)) (node (lf 6510272537) (lf 1152998479011282956) (lf 6510272537) (lf 6510272537)) (lf 16980599003) (lf 1144021518205829148))))) (node (node (node (node (node (lf 548869) (lf 1144001176099864606) (lf 548869) (lf 548869)) (node (lf 385063) (lf 1144050658216755320) (lf 385063) (lf 385063)) (node (lf 8120967193) (lf 8707754992490189996044) (lf 8120967193) (lf 8120967193)) (lf 2072701)) (node (node (lf 1216014783430770694) (lf 126457260564582) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 4362543129) (lf 1153019920293822476) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 990895278289190972) (lf 70925010329681) (lf 70925010329681)) (lf 8658034753)) (node (node (lf 51129237069837) (lf 1008908580776837178) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 1153057307581481030) (lf 4228243487) (lf 4228243487)) (node (lf 136904835670185) (lf 1062970465587003472) (lf 136904835670185) (lf 136904835670185)) (lf 3178813)) (node (node (lf 12148121769) (lf 9150593953745941037086) (lf 12148121769) (lf 12148121769)) (node (lf 1679499) (lf 891787497708224520) (lf 1679499) (lf 1679499)) (lf 111830139851395718072385586) (lf 3473785))) (node (node (node (lf 1597603) (lf 878307491996762156) (lf 1597603) (lf 1597603)) (node (lf 12953395345) (lf 806229004821676040) (lf 12953395345) (lf 12953395345)) (node (lf 1810525) (lf 8781650055176219508748) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 14295474329) (lf 1035945575126450262) (lf 14295474329) (lf 14295474329)) (node (lf 855787295844221082) (lf 990895278289027123) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 9445777904215524180028) (lf 1876069) (lf 1876069)) (lf 1157563659344150720)) (node (node (lf 14832607389) (lf 1117019161089736806) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865320508) (lf 1044956067815817308) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1941613) (lf 8707908158857985982556) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 15503515811) (lf 900822191598682156) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 999873890375827464) (lf 5436465223) (lf 5436465223)) (lf 8121131109) (lf 107212988088350))) (node (node (node (lf 1188963496369373188) (lf 1135014320561684532) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 1071931486091722760) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 84667764604954) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 1135032459752079460) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977645) (lf 108859637678148) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029942616135) (lf 140746078945348) (lf 61029942616135) (lf 61029942616135)) (lf 3260685)) (node (node (lf 12953313437) (lf 8486258964412544385052) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 1153057309863182440) (lf 1859779) (lf 1859779)) (lf 1135037413930598572) (lf 3195229)) (node (node (lf 1384585) (lf 9298023803242437673012) (lf 1384585) (lf 1384585)) (node (lf 6107619411) (lf 9445777875628221857800) (lf 6107619411) (lf 6107619411)) (lf 16443547829) (lf 954870333587488792))) (node (node (node (lf 147336437276676) (lf 963877535526600768) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564857) (lf 990890333708189708) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 9445732849527552720922) (lf 140202833862871) (lf 140202833862871)) (lf 2105473)) (node (node (lf 17044376608787) (lf 1008892088102420508) (lf 17044376608787) (lf 17044376608787)) (node (lf 139100906021037) (lf 135805524607044) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 990900775847329862) (lf 57731273498665) (lf 57731273498665)) (lf 3375401)) (node (node (lf 15101075601) (lf 963880281889751068) (lf 15101075601) (lf 15101075601)) (node (lf 15570903238) (lf 6936669400828223897608) (lf 15570903238) (lf 15570903238)) (lf 1144045712428351662) (lf 3244397)) (node (node (lf 1342130966965370914) (lf 9298167925027583557696) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 122609976631495) (lf 8191201122429109239820) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315284712) (lf 109964250284060)))) (node (node (node (node (lf 548883) (lf 109964250382376) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 9150593984532266614870) (lf 16040452263) (lf 16040452263)) (node (lf 6241869851) (lf 999876089399083020) (lf 6241869851) (lf 6241869851)) (lf 68726792364093)) (node (node (lf 1187977) (lf 139651400097918) (lf 1187977) (lf 1187977)) (node (lf 8120639513) (lf 98416626008090) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 1071960072789819452) (lf 8657838161) (lf 8657838161)) (lf 141304359002337)) (node (node (lf 10537361549) (lf 1135012668878323776) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 135804450734160) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129196200) (lf 1062971565098647632) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375425)) (node (node (lf 98967590600866) (lf 1026930677478359080) (lf 98967590600866) (lf 98967590600866)) (node (lf 1695883) (lf 1044909887320522760) (lf 1695883) (lf 1695883)) (lf 2007251) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1116999921515298860) (lf 4630618117) (lf 4630618117)) (node (lf 105564794618000) (lf 135798813392904) (lf 105564794618000) (lf 105564794618000)) (node (lf 53332555767837) (lf 9445777877827245113356) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653501)) (node (node (lf 116558702772370) (lf 1026943869671735392) (lf 116558702772370) (lf 116558702772370)) (node (lf 1126004372998078618) (lf 1044938474622779443) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418583777378) (lf 108857020432452) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3252619)) (node (node (lf 1302559) (lf 1008916277895102488) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1071977664975962163) (lf 17248559295) (lf 17248559295)) (node (lf 68726792478765) (lf 8707908159957497610334) (lf 68726792478765) (lf 68726792478765)) (lf 3162443)) (node (node (lf 8486285992611741450374) (lf 9298023798844391161900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 1152996279988125704) (lf 6375989319) (lf 6375989319)) (lf 8389566549) (lf 107214867136570))) (node (node (node (lf 110511187370119) (lf 963877535123947578) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685090997) (lf 846775145632071692) (lf 12685090997) (lf 12685090997)) (node (lf 9298154428528259072156) (lf 1071941381092048922) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985951)) (node (node (lf 14429642887) (lf 1117019164512288870) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 7986610244) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407277777095) (lf 1071977664975962180) (lf 131407277777095) (lf 131407277777095)) (lf 3211535)) (node (node (lf 15100797081) (lf 7084324429206577840156) (lf 15100797081) (lf 15100797081)) (node (lf 1630279) (lf 1153057310265835630) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3162463)) (node (node (lf 12416524425) (lf 8265105214304626065460) (lf 12416524425) (lf 12416524425)) (node (lf 8043744303020015894674) (lf 7305604284502109274124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951) (lf 1026927927625547800))) (node (node (node (lf 95118293082253) (lf 1026927930309902400) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466535) (lf 1112511163147206668) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 891816085010546748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658083961)) (node (node (lf 10404224882845128286226) (lf 1026913083681701928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971869) (lf 135805658841156) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121032805) (lf 1071965570347958342) (lf 8121032805) (lf 8121032805)) (lf 3162411)) (node (node (lf 1008911880251736208) (lf 1144024266984898588) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 127556839325832) (lf 8559982879317617229832) (lf 127556839325832) (lf 127556839325832)) (lf 8657952873) (lf 3441009)) (node (node (lf 7315234829) (lf 9372081002112122585152) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951382) (lf 891789696731480076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315186360) (lf 1008913529384468508)))) (node (node (node (node (lf 1204359) (lf 1026913083346157608) (lf 1204359) (lf 1204359)) (node (lf 12953444525) (lf 9150621013826612281444) (lf 12953444525) (lf 12953444525)) (node (lf 14832853203) (lf 1152998479011381260) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672121417788)) (node (node (lf 1269907) (lf 1026937272601968724) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 1112516661644951578) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 8781641074365243818044) (lf 17248821469) (lf 17248821469)) (lf 141304358772929)) (node (node (lf 12684861595) (lf 126457260146790) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 129750358917200) (lf 17114325179) (lf 17114325179)) (node (lf 893035) (lf 1071984262045827152) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 125356406571176) (lf 9150611973642008690728) (lf 125356406571176) (lf 125356406571176)) (node (lf 1794187) (lf 891787498379329544) (lf 1794187) (lf 1794187)) (lf 2056419) (lf 3359103))) (node (node (node (lf 581639) (lf 109964250431534) (lf 581639) (lf 581639)) (node (lf 434227) (lf 74772159815688) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 846761396904886298) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664395965)) (node (node (lf 1677910035) (lf 1135030260728823904) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 1062952873400696883) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241507) (lf 1062958370958917700) (lf 15638241507) (lf 15638241507)) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 8265096191712208519192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 1062971565098647603) (lf 17248559293) (lf 17248559293)) (node (lf 68726792429613) (lf 8781713156148537688168) (lf 68726792429613) (lf 68726792429613)) (lf 3293515)) (node (node (lf 10920940896786378440712) (lf 9150593961442522431532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 778319) (lf 8781641045777941495816) (lf 778319) (lf 778319)) (lf 16980582645) (lf 125353990381668))) (node (node (node (lf 756688309946753158) (lf 1035935129162006586) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16443220149) (lf 76973800456204) (lf 16443220149) (lf 16443220149)) (node (lf 53332690034719) (lf 1044919782925271066) (lf 53332690034719) (lf 53332690034719)) (lf 140204578824415)) (node (node (lf 3825410057) (lf 1144050654123114616) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 120954265763908) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 1071978764487606340) (lf 131407143297191) (lf 131407143297191)) (lf 3326223)) (node (node (lf 10537345169) (lf 7084360458003596869660) (lf 10537345169) (lf 10537345169)) (node (lf 127007486189767) (lf 7305541231908302716936) (lf 127007486189767) (lf 127007486189767)) (lf 69826438291503) (lf 3318163)) (node (node (lf 3959808045) (lf 1035937877941076026) (lf 3959808045) (lf 3959808045)) (node (lf 6241820741) (lf 8559982881516640485388) (lf 6241820741) (lf 6241820741)) (lf 2023655) (lf 1144021517937393688))) (node (node (node (lf 7527046286980976582794) (lf 1135014321366990912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2023615) (lf 1062947927746248716) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 1044938474622844988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658083905)) (node (node (lf 10404369013426501148690) (lf 109962706681900) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808194401697948) (lf 140754065293380) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835916005) (lf 9445723866517553774662) (lf 136904835916005) (lf 136904835916005)) (lf 3326251)) (node (node (lf 319523) (lf 9298167905236374257692) (lf 319523) (lf 319523)) (node (lf 745539) (lf 846751501300236296) (lf 745539) (lf 745539)) (lf 7315726417) (lf 3424627)) (node (node (lf 1941677) (lf 1117010368754810966) (lf 1941677) (lf 1941677)) (node (lf 8120885333) (lf 1044912086343778316) (lf 8120885333) (lf 8120885333)) (lf 8523833403) (lf 1134992877333479452)))) (node (node (node (node (lf 1335435) (lf 1135014319756378152) (lf 1335435) (lf 1335435)) (node (lf 12953444497) (lf 135805658841139) (lf 12953444497) (lf 12953444497)) (node (lf 16846151899) (lf 8781641047976964751372) (lf 16846151899) (lf 16846151899)) (lf 141304224768189)) (node (node (lf 12147957907) (lf 1135023667417153620) (lf 12147957907) (lf 12147957907)) (node (lf 1531963) (lf 891816085010481203) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8781650081564498575420) (lf 15504023779) (lf 15504023779)) (lf 1157564759124410592)) (node (node (lf 1548445) (lf 1135030261064368224) (lf 1548445) (lf 1548445)) (node (lf 9371810785588751483038) (lf 140749501890640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906726115) (lf 1153052355081388112) (lf 15906726115) (lf 15906726115)) (lf 3260741)) (node (node (lf 11342766243) (lf 900818893063749676) (lf 11342766243) (lf 11342766243)) (node (lf 14832738445) (lf 8707754990291166740488) (lf 14832738445) (lf 14832738445)) (lf 1859763) (lf 3473791))) (node (node (node (lf 13355901063) (lf 878304193998700596) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 990890333439754248) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 8707709964190497603610) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 10268893331) (lf 1035953267949748324) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 1153024867290284083) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 122052099571780) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 14966579351) (lf 9150593950447406153752) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 1062977063395098728) (lf 565315) (lf 565315)) (lf 139104127590573) (lf 3244369)) (node (node (lf 15637749927) (lf 1008916279371497518) (lf 15637749927) (lf 15637749927)) (node (lf 16040845519) (lf 8781650052977196253192) (lf 16040845519) (lf 16040845519)) (lf 16980549861) (lf 878294296514854936))) (node (node (node (lf 900812294652559497) (lf 1144021520219095098) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 417831) (lf 98415686582284) (lf 417831) (lf 417831)) (node (lf 69825364418591) (lf 8191345245313766752282) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 1253513) (lf 837755302262030364) (lf 1253513) (lf 1253513)) (node (lf 95509714816837451367415836) (lf 135805256138820) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870068535266164902) (lf 1153049056546455620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293467)) (node (node (lf 15101075613) (lf 8264979100320919928860) (lf 15101075613) (lf 15101075613)) (node (lf 7896134315035445444742) (lf 8559919828922833928200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1144045712696983758) (lf 3457381)) (node (node (lf 1342104577880981538) (lf 1144024269400817728) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16443482325) (lf 846753700323491852) (lf 16443482325) (lf 16443482325)) (lf 113643749955258445950943288) (lf 878300893853155356))) (node (node (node (lf 148437157003270) (lf 117661167542358) (lf 148437157003270) (lf 148437157003270)) (node (lf 4362543157) (lf 1071955127001006092) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 891816085681651772) (lf 53332690051153) (lf 53332690051153)) (lf 8658067553)) (node (node (lf 8043618171440365453450) (lf 864790094165835828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 135802974240838) (lf 4362592315) (lf 4362592315)) (node (lf 136904835915945) (lf 9445732873716808532038) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 12148088995) (lf 9298275991627431346204) (lf 12148088995) (lf 12148088995)) (node (lf 1695949) (lf 8560136001704948105224) (lf 1695949) (lf 1695949)) (lf 1657395038999347280) (lf 3375481)) (node (node (lf 12684992653) (lf 1144037464077221984) (lf 12684992653) (lf 12684992653)) (node (lf 8120885273) (lf 891789697402585100) (lf 8120885273) (lf 8120885273)) (lf 16980598971) (lf 878294296917508126))))))
set_option maxRecDepth 524288 in
private def p26162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c398878d0e4d39f61bf838b089139ee24b833d011e39e60908e7781be05ca361c78d0d85399e06f8e669ceb0ce473640bb806e0d0435d86cf0e4e011c024808101060d4c05d8307033239aa361c6c31ce539b601c8e6c9ce707bc0344e71865a08441184e6f811238ba736c03b04f9399e73380ae9afb01840468d7c9cd7380c023828b1ac939a61df8415092611c2733c01700ad365e6cb81b28d7f1c3435f4e658b7e18f2731c60f0871398601a8e029cbf16fc3214e5d882e168a72dc00d01e91abe01786ae99df33bc1d783b11a213966716855e9c431a8c71086a49caf008c0584e558bc21a9a729c5b70c79394635d8e4f8f1a1b0a726c3450735392e639860918f9383e0318e0e85570904155474b8e961dac38f4e49824210542244e47880610ea62fcc5f183204245ea4c5f820a042c62f46db80561b6a722c5a31c5a0d1c1cd4e4381be05aa3b2c7850ec939060858d069c7f0f242d14e3d824205b23bac7750b0d38de71b80f4822b045404b80b29c770a8462e4e398032064271bc00d03c938d600281e49c671704716404d805e12ac357404b809a00040254e3187ae3752717c0611af9374e2ec8dd2855309041544df3882a37ca6e8c5d91ba138b629285230b4538ae197827d0bca1a9a677ccfd19de0ed46744cfd87560ea467e4db5882a385c6da84749c5304842244e2781a602ba315c4950c55389632d84749c4719442b24e218b6e190a70fc5ff05511c1e1a385a28ddf1bbc3c587069c3b120421c405981be0162384c76b0e111b2e38686ca9c3704140354e198c9a15923a3c78d0e8d0fc62ec83f09c2f1054328849108e938562e0863c9c2716fc2854e1180c6025c6c94e0f812e108407d4e0d805601a2705c5d90baa11ba704c38506fe381e26785628db7019c36086c30f161e3436d86bb01e200240244e05824e05ca2f1c5e30b45380e01580488dbb1dac36e462b8ca211d230fc61f0c56168a700c1f3045137fe12282430051344e2448c188917122c689848309123492689c48b1a1611f4689448b890a123c2458d028ed3066c26444778eae1da2239c477071611ca6fec0c907dd1bfe2ea83170dfd19862ea86609bf717cc2e6866b0aaa1922153c06304820a9a6fcc0811bef011c366c6cd0f161ae26fac26b04ce050a6f9c493089937c60198def80d21b0c3c686bb008d1ce639c837c9bdb0cfc01783c1069637ae38d873c9bd300bc6f3c06907823796365870d0e85378e14a80ac854f0c5415345eb8ba617aa6f0c255015935e62e98d788d7b1df435e47dd9bc21f8416187dc9bc30b1416c882291af19dc46b4d678ba6359a46bc68711ad368e6d18248900f0a6c6b342a384720a8a400c2ff060a200437e88068f2f1e643cb4ddf8ba60a642f44ddd882204cc0784ddb9b9601a26ecc6cf0e371e3438d4dd79aaa1b026eac33f1b9b00bc6e680669af3141c6bc4dd3819a37461e483f09b9f0cfc0348dcd8696372e365870d0e451e56394877d0da11c5e093844c8e2b1c5438b87948df71e1437d4dc983160bca6e3c06305ca36426e2c5c30165370e0d184dc8ff71fcc33787fa9b8312d42d14d9f8ba60a646cf4dbf8ba6140c2f44dbd8ba6367a459c8d70cea22ca6dcc5990c7d21ce18d856290d321cc343868510d122ee34288ba9acb06cc1318d650dcd1bf618b8db88d6b1ad437e4249846e09226ddc5d50bf219726dcc0630482180c15747838f0a1e0a6dbc5bf0c7d22ee33788ba9b57018c1208daa9b6b17e431e46ed8dda1dcc3c34db38df21e026d8c5c30c7d36be2e185f90c7d36b635a87149b570c341534da98ba616e46d282690bd1369e2e985bd052a17a26d2c49f09b9368e38886f98f221be237fc6030cc11ade35b86ff04c5368638986eb8f0a1baa3b0c7990ec1367e2db85e88ee31dcc3b8459b8b3609f26cec5f90b45366e107827c90e721cc34588b29a9b09046a64d998482175430185a29a9b180c6a64d978ec21e643734d9582f606ba6c9c41b01f5191609d813901fe0904154859304f91906322858b0c81364612085ff0559363e2ec80c507920fba6c6c5d30b7224e26c5c241054d36261808d878652098c6b2870e9277174c49d4d858bae069c25184da9b0718b43538447053216ec2f64d818b8a130a19dc11d00e70184039432f86760cbc13e4d7f80c2080c1d080748ecf1d9c38ec77d0e3935f61cf812900e517be14b85ee86c30d0c1b04d7b8ba635e614c85ee927b24f413a8662927f162c2cc83e0927b17541f785990cb9137e0d184de92730a642f64937926e24e449e83f5127d24ee14d85ec926f24d449d83f7126d24d61fd8401126935de0d5849f09b535d62dc85e69ae71e2c3774d71867e12ac016834c8d5f01a436286af0e3a0d326b7c6c70deb1dac3a546b18d621bd26b6c0df015935ae20e85a28de31e343784d539aa61bc26b4c0350091359e2db85ea8e4b1e2c3924d658f321bfa6b1c30f04253586377878b0d81357e01b80829abb0dd40f04d5b8d8235663c586cc9aaf037413e4d558f161b6a6a9c78d0d9d185621685af0c2935461df85669a9f175c0d1827c9a9b0c5c15742ab862e180c1554d4b830200a26a4c5d50ab2351e0d584e09333139427889989a8b068c26d4d4389ca126c2574d41818a0fba69fc1d1038609f269ec27f05660c8a264c49b0991) (q (ReplayFast.packedGroup 6 0x1cc6257875b0e6135766ae8d829db71a3431f4ddd8772377276cc37f071a152276bc3c907dd3b5625385489da714742a44ed1838a08ca70fc08f038e08b47388233041e387c6abc0e51aad3b3e1f580d09d9b1b2c0334ecb86961d5639287188e5712f42a4446188c21d543954ec98e4e393c0334ec78b8218fa762c7250d713a6638e834a88df18ac3288e988197194423740c7818e032c0144ec39ab20202760c6dd0da6020275fc3d106953af66a981e09d7704941cf80788113022475b43a5874a2f8c08e83a517c63ae60468eb783ea01c275ac3950c553aae742834c9d3b39b402b4e178dee1ce2646c1c904650e961d28c87191a3a741db8c89027a30ec0838e169d3b32341d28c87076e32247558e169d330e542af4e179c6231c2646cc8d03de385c74c8c8d074a321c0f78e9d1c1a2de406f806b0206383c0478eb5093205aa70cc17d1c313ad6047833d02d13a7664685171d393ac619e808f02e13a7636083a5190e3ac474e4eb389e20122758c409081e30ec757c10d1ce93ab604781d304613aae0818e0e9d530f5c1a54e9f82f600a274cc3a5191a3a6436040f3881e03ca74ccc871d32041c61d85171d3d3a6628b8e989d4f0cf41184d3d821a34f2752c4d71b293a8e210862a9d4319443514e99825e3a6461d8e9f827a32242058e9d8db20cfc6384e999aaa103c74c80f09d37355420780f51d33003c36c4e97898e0d5274ac033008d3a4e0e380569d1f0a7c0f24e0f820e383c61d4e75812e03ea735c0571c270cb473a477d8056019a1d2cc8d03de31c401783a500d11cd606f8056874b1cd41db8c89082a124c64683b9191e1df40978c71076631fc1d281210d821b146ac871d1cd62de40198d7100fe322c10284cf1c12158c6a88df3089214943288e149bfb0edc644477d8e6a0e940908c8d15462a941dc83b3076e323c63f8c89092610543ae877908e237f464883eb0d8a15d438e8c8b1a7e133c747877d0b6e384a747c44b07a231c4745c02f06951cd66468e8b092e32440f785751916124c644873502aa053c0a9812f1d1e1b3c3688e4f0e5238345bc81d300be0d9463f8e9187ca1e62747ce4303a608c402f820506ca021c01b8c7e9d173a2c39a8121191a07bc7068e6b16f13a3609f827c9d171cd40908c8d0d8235640978e6b1c85381e1de8e069cd72a8c552808f1cd60534196833d067239b46488575191639de0e980569cd7023c73b4e4396f238ce01980808e6b04846468aa3154a1cd46fe8497192215d42b58c8b191e07bc7068b79011e074c7388e4301ca059406e8e329c87023c0b48e1f9cea015a70bc069005e31c26fec1ef1c1a385c5bc478f81b2038413e4735824232343608d590e6a1e3c24b8c910aea15ac6458c8f0926322423d8e1f1bf938ce13e820f046138961de835e9c3f04cc208846107c60f9463f83bd099e0d8c01880809c3312dc26584a48f1f3234090878f1bfb384461d478f9bfa1b043c78e17811e390a3c7c7251ab22a8c5528b79006602040418133040a322420a875d077e3244238878f0aea31fc64584cf07ce38242b18df31c6611226fec6c11ab2323c2b58c91067a05bc0478b791bbb00cc6dac20b0105360e01980828f1f10543c74d3d812e02ba67ec0690002020a677c603062e0aa249ec1331bba00240404935804602b20e7c4cf06c107060e081cf04f91e6601b83528f23020c00581e08f1f11c43c6c3e306a51e2e0158e6a8f0b0e746c1464580c619123bec3bf1b69013619f804c8ef7149470c462b877e18aa3bcc3bf1c491da62e787688eef175449e45df880e24d2264c5cf09910d2e19f834a86930cfc1a4434d867e0d322e5c5cb0bbd192e2e6864a8c931734324435186820d421aac34106a9092e11b824a86a70d041a9477585fe34f23b9c2411c3d1d7e67783a719f91d761df8e168e671e1439942638f0a098a386c7850eb91ace38686b28def1c3437b46e18e1a1b8236bc70d0dad1c0e3c6870280271e34009475b8ee61d7a3abc7910ee9024e3c880928e9f1e443c747378f221d6a382c7910e091b8e3cc86e28e171d5c38546ad8efa1ab2394c77d0e511b663c586d88d531e2c35447358f161d3a2c3c77b0b0d1cce3bb85868e631de42c3437d8e6a0df2397c73306f91c0e398837c8e031cdc1be46d98e5e0df2131c70304c51aae380826281271b6404940138d56004a359c6b300251ab635680128d531aa40094d5f8766357a403c5d3100d37ee1848dfa9b87175c6e14dbf879a37f26d4c2991b7d369627b8da89b27175c6d24d8d80c6364a6bac5d31ae917be2e985ee9273174c49c4d778bae35da26fc5d709bd03f603180fc81f3018c07c40ff80c603fa080c06302010d8e1a1836286bb0d0c1ae465d8baa1972157c241055d0ab612082ac8ccb1754332465f8baa197a07dc06301f50f3e1a283ce80ef018403b407980c201e2038c06100e117b62e985ec8bd3174c2f445e78ba6179a331c5d50cc513762eb84dc9a8f175c6a344e18bae138226cc5d709b135162eb8d4489b7175c26d435f86860d7a252c347094901d603080749a8317646a043ed8bb20fb21f7c5d907dd0fce2ec83f290030c0c400476b8a0636323aac76b0ea906be26b81ae9d1309f40708e8784a202b2742c71b0d753a0e1de839a9cbb106472e4e818d861b3a73fc3e506fa) (ReplayFast.packedGroup 6 0x177e49b85df14120ff41fc8a0c9413282c2018a0e8bbf10142ef83ff14113d7605a80af047e3d727e3cfc709e213d45014fc7932613bc4c74fc585be0b7413f824a9f8704bc2384fc187ae10d27dfc40b07521c0a7dec6c51c9e1c7439e834b07820f4423d844a88a300dc1aa444b88960e0c2284fbb89120f02231c64708c53ee60898d8c8e970d2c3a584369f6f00ac7dac0331b0602047018047060e02e40cc878a849f038c12780ac9f670eb41e04eed811e3bb27d8c6c90daa01a400080809f5f145c0f24fad806a0d4a7d5c48907ae0f046f5834a9f5300bc033454d850a3ea203ac3a100e9151e2a383850a99136e0d584da9bff108407e41a5805237fc0d2827c9f5306dc6d0cda106513e9e2fd85fd07353e9618486489f4700640ca41cf86ca00f40e74fa1873e04942244f9f8d4a1a8c2db89388d5f0cfc3574f9d8bf21a3c31d42a38bee0a8a7cdc5f30c913e66336830506493e5e28e854a9f2b17e43304e1d881638727afc13308223d7c0404d978d8a393c38e8d9706993e4e20a83bf07351d0e3a18d5e9aa319446a84665863a19927c8c3cf1ea905e628986070a9505de0bc81770dd1365e01a86bb0e4e011c02483550516365a7a0cf411ce91ba60d986e9095d3e3e1ca85488dd31cdc3744f8d872a11227c5c53306993e2624880ca9eef1d0c1e04ec380563dda355c6ab07813a3e0928f1a81970efc0654e359d861ae2378c6f11c9e145c0f7870300d210240028e8f01fd03b63788e4f0a2e07bc381806b00d203b471a4f8786fa1bd421a4f85821a04f473a4f83897a3bfa7c0c5d30a153dfe0e481f704653df635686c49ef718b424b844d1ef30e542a24f7780d23dd67278f750e7a0f027bac0350d821b1439286bd008e0ff41a94f73867a08ca7b8cec30e753dbe1d68f6f07811d0e36b87429edf1cec6ac8e328d571afc3a1409381261aaa7b4cf6906a93c3e31684469de30e9c0158f0f1de13db6394873e9bcb37940334ef1806a1aec3938ef09ed7103c3814f6989ce35a27b3cd591ea53aa60168ea89ecb1c6c1a54f638a3a15927b0c71917c53d7e36b87389bb337641a64f5d812a09f27adc029014206527acc6bf00913d5e00b80b09eab3c342a44f53806e0ecc040472f8e521cba5f1c02d17c53d460d8822c9e9f1c6c1a64f4d8a2e1c0a7a5c51703c13c7e07f8f1f01f53d2614185ca9e8f082c6af4f45889a11242e085fb0b451ace35987230699197e30183170cbd3d0e19082309e830c5407f4075811607f403a4f3f825e021279ec3f506a53cee0978e7487e703341f94f39876a1b6279bcf1100d93cd61ee8f0c879b0f341f84f338232025c07f4f31873603fc30282a89e5f1aec727877c9e5b02641f383ce9e5706140144e9787623a5a6cbc19b1b2e1da2794c01903253c761a18f1c9e4f04bc0404f25808209f2791c3150551356e0408d5b00cd3c861ce863307be113a78fc3150ee52a8e55185a29e173c440334edd83de01320e7c3bd039d0e961d28edd1e363c2a78ec51d1d053c6e1d0808d03fa01da645c5bd19153c2e3c680df1e161e341d2808f03a612f474981f71c713c2e3c680df1e153c661db813301093c5e05685c9015d3c2e3c68f0b011e071c02f4f15892e1132789c0691e23372c1a64f0f9c9e01a2786c5210a3e168a785c78d011e0d9c01e8e2781be3a4a6fec355040a13142b14c8f8e521d22643c3e506a531fe72e85a30a420e6a638c4a706991d4638187509877364c2b14be38696011c1e88e2696f30edc6c1478d97c61e346438b79006600ac76e83a518e20f5c718834b020e1c643918c3b1ab21afc04b8dfd01f631fc02383830846323c0698ef5015e13041f04ef186aa13ac7304db58a3a381a644c3b71de11e363c683a5191212f41ce81f70392153428881970c6618b4645c2950bd52a8e04c83ce8f1b32243c68be3074a0e7463881f716f200cc0158edd15463bd46478c7f0d9e1b4438d86bd0696012402383d10362034c77e4aa580460642551c39d18e207dc645834300662a8c55284a7098212e41a68e5d0e321c8c6ac86bf009231fc647851d077a0e6c2a584f5111218b42f34c7f877236d23c6cc890f1a0e941ce84bd039207dc3958ef50a1a147c27081a703211e365f18c8b16f231fc1d983a5073a00cc0158aa3154a07dc6388f0b191e147477a854b094e130425c8621069a39742d1871907ba02641e787250f193c2e1d984c70416383e1aa87951abd32265f18c71067e2de40158edd1e16321c1eb8e310696041c38c87231876356436580691bfa383c73a8c8908120edc36c81d91b053c2e5f183711e1631c2728ce0d1ca2380a785c3a5073a2de4019802b1dba0e9425e8ef5191e0ee41058d830d9e1b4438d86bd0696011c1e880d31dfd3c260f485489c8707a40344dfd825e04f46fe8e429e0f04ec7444f058c42168a781c4230b453c061ce85451c9b18cc3108e5d1c9a168a77fc1f703923bf60c88023015d3bee18987729df3146436c4ef79ca2019a77ac51d1de707dc2a44ef182660202777c6c11ab23772776c1c100ad3bae31385a29dd30e7431685448f231b2436086b11ab21e42773c00b01053b960fb8e1e9dc71b3c727806a9dbb047476e4ee18d8201b276fc3170c06199276ecedd18e1370625d8dc09dab3b541a64edd97c6040c7188121190d))) (q (q (ReplayFast.packedGroup 6 0xbfc3db8157028a1f34401828708b6192c3d08dad0651405620387cca0271c54309458b80c6362c15682670b1617b2808c5ab0491403e34d82971acd40363e68405112d402e0e38190a013155433b85f71f492276031889c86370c6c331500786260aba802c1331941400e18985649e4b007c72dcc8b1af6064a6ebc13f02823bb26b9c06305ce364245dc7970c9107766b98d5503c6077c1bd8e5a80fb01ec03e86a903ba1b623f9c40f1e4a375c03547d98fb213d43f948b3917622ca797c02b00663cbc0245001840a08aa7ffc4a713ed224e2de8ffc81e3224c0784d5d8d82356436486b11ab936861428da103653ff614a85ec93c30ecc4f04ffb820a0a8403682df0e131c2436348b787320e1c0fb854a91270dcc04047e9840a08c2219c7e9116e10cc4494ff98dd606ca7fbc7970dcd22761898d8a8fd31fa4217843111391fa63f4842d0fed3fd61a183451a393fce3468d668eb316ec49d46558caa050423a412d8dae1d6203cc12d00f13fc60df84d31b2918de31b85a29fdf1134224839b0c6e18941ee87069fbb09340e6818e83ff0edc7ee407983fe01e27f6c03d00b53fae39d8fe99ab23d1a74bc0371d2d08a604780df00ae00c40418081040a04bc709822902d207a4081806a9d8b04bc069816c9b1b2fe40f58c788847025c75784231b1a381678b83e1015d35a600c8d8506c11b7e24f84d886f300d46b48ec51d2d0dde1998e04801f0ddc00783791fce0a8436f86b103c907e609181f900e13f9e150810901e93f6604d813901f53f0e12a818e9f1f047c19bc33705f93da60de817b031d3c9608380f09e1f35bc0354ef7838e023c1194ed1898212e42d14dfd87063e3a6f2c17b1d110bae17586409a8300b439e873b0e7e1c6c39286bd1ed20d323ccc3b30f31278e25e82038742080c76949e1806e35643928dfd01051c0628b81ed05420df438086dd0d6203d44e8c00d1f5d273e016834a939b123c1e047998e4a356401b879901020f8c7e149878d8a1af401984031fa1260e01a835492e312f42a3474d88723b343a64963820e38c23a4c7490e3a0d224acc62f0a8d0cc61988ed091ff10542488f0e8d5700ac355478d807e3c9208ac6370c66170c47f81150b823f644e68121016a034c06f878d12b203640b0802f091e25c420a8f85075a1aac1e08fd31bc92566017898317011e362e085c3024202d406f8637022a01944ac878c92bf041449e49598b82170c09080b501b2037c0a5816101a618dc31988ff1fb204544e6898712e210547c2844906fe11d462c82ab020a257c4b182b312b1261e5d5802f130e10547c2803318b2011c0828ef6939b048405a80d301be2e4466189858056260e24786aa822b18cc08a808d17f10456319812111fe04544c1848f1825260e31981210b82170c05a80df022a2d8401680d30d56304a4b8c5c30b8216dc2c783ef12e2278416489d1139a0fdc4e741158b82170c05a814b01b2037c7ec88ff0c6616dc2c78fa1022a10541f78987130a260c5de813316e1261e24784851a1d261606985c10b6e260c4c3898493c327944f083f713c5261e01680330266011c68786bd0e7e3eca4c2cc591f6600cc39f86bd1fa1260e4c1898707ee26124b9ce57032925c62e085b70b1e25d44b88d4107ee25ca7f2c2a901fd3f662e185c10886058c05a4e8386863a0a6f7c033075a38cc3668fd09a3b03141f848ff8b8617042df88ff1a3a110c7ef80b291cb23a447183f711c91aae01983ad0d56011a68ecfe511fe18cc31485c30b8216fc7f38bc91a3a30cc7ec80d31a6700cc0158dee9a3b2f240698fa11a3a105420d8033075a34cc63581331c661b4435e8fd119c53f9e06f8fe49e4703fc79180fa9fcb23fc2e185c10b7e3f8e0588fdf8046064a7abcf5700ad3f660f4819691ff17042e188ff1fb13f6e1d987989fb3048405a48ff8c6e18cc31485c101be23fc6718bc901a632ac7ec86b91ab23f6c7ef8c33020a31ac0a58fe188363aba7efc1631f42105420d8d1d1a6631ac1d68fdd826638ca7edc0d317923f6435c86bb1c9e00b40338c3302c63e8420a841b1a6624f46354fd98362012a47fc6330c52037c5e48637195606c406985c300961aec7278ce3005a16442c48e2f1866019c0348103020a0b4c1668c6b01b223fc04b81bb065a3a2203bc39f024a01da6e7c6390c6e130a235c46b063a198a4a7c3ef0bbd253616682d3058227024a5c94d057a252c159894e857b253415b82bd1339264e6e7899309d226427ebc1f71f2d38d60198e3500913f560f781eb194526961d4899b89060f024a6c94d13360b244d242f7848208fc17b4fd3970204145b84e558c5239524d4cfd3135e268c15989a89fa73f4c4d282bf13393f4e15c82cb1335276e4ee89db09e62632061c02d1d563f4205fc0c3017e00a27e8c02d008d3f3e01780689f9b0eb40414df7875a00cc6fb808291df13d44774fcb847e09140594f0b824e18c422542f7824e0cdc31882f6927b35546ac83b7127912d625a8e5c93ef00bc7854931819200a2265c4cb0ac524be31485c5089501fe019807e925b24b44fb892f07f624c24fbc3ff07fa27ea496c9f5125a101c4fb4d89833236227e4c0370766021a7a4c5ab1e91373e27a84eb1409283e0178dce941b175c2ea855e941700cc0244a09807e0d8249bc4fd0bd9) (ReplayFast.packedGroup 6 0x2b040818a1f1532041455e808f01be0ccc1bb8169092604bc59d841101ed287e0818a1f046a106c04b80ff1cea0c5406f8fd91dd92b0616f8a7d005e08f411d833f0d5200cc5228bed165e08dc1d680670d8a393c38e873d18fa2a6408c834d07823ef42998ac1169131f66aa8bed165e08f411c893d01de2cec097808f0242037c249816a97db0b7c53e8ae9170b00bc5a6c3ad1f552b0e12a86fd0f1e02b211bc2df14fa08dc7278069005e2ba211bc73d05be29f41d68237047a08ec4e68b4d067a2b0c3608ae9067e00bc35480331dee2912561c6cf05be29f41d68a1f046a383474f8a44958312242478b2f0c5a2d3216fc237023a0234038423783d208e411d81f514fa08dc59781f3157a07dc5a48faf0d620b7c58c46ef8242037c735817285bf1b241d6806b1f62386c081812f1c222a6211bc1f514fa07a411c823b03e607dc55e8b491f5e1bbc11c82370216183c16f4963806a3f4240bc3a7130503e608882a5027603e2114c22919210a6e14d85ea845331f475c86cf10062fb44b18b8515862b04017881700d207a41148ca70ae2387c6564229875a258c5c2880317da2b0c56081d30451205e4018bed0d8a1c7474583d11d721cf41d683c108f6205c656856d195612242418c9919420e7472448179d721cf44018bed075a0f0401786c50e3a0d347458963170a1c9c7848c99102e329c0e78c85006e3cf240bc4ab102e07dc6554f099d723bfe39e8ec29d733ae464c871b1c9e200c5f68963170a023c63e802f1f523a2c1a6806902060f440f48817194e074c7334817894e12ac655839d1da6205a75cceb91d870eb47dd4eb99c9e1cec6ac8963170a200c5f68ac315820eb474fc1c70451371e0178faa9b6714a436c4c4387760e6a4b1c96310062fb24c3c3c11e9a1cf24b1c07d19211fc604f802880fb31f4016807d0e7a1c6c1a68e4f00d2019c4e7873f0d7a00cc2998cab094e0f440818c7d005a3f4475980d31dfe329a03ec03318fa00b403e898718860eb41e0896308f632643f88ca1082a36cc36286bd0e3a3f4420189ce9b67129c5618ac100ce01a408181e90a6632ac1ce8f2108920f747aa47f1894e31f4016833f08a63d7c3f885130a521b3c6558e4f073a3c240344987930e01f26d5c3a908fe0f024c3c097021a129c63e83ad0782261c0f48533195635ce2a38d3b9bfa3c7a4c3c02d00d2261c507486d87a2283a03ec07d134a328203ecc7d005a0d3439186cb00fa21b464c407d98fa00b41a689f70e320cfc20a8f85188635641d68d83010203ac073807c990f322c28848cb82322f8a383c3450e0d231e04b8be291870dcc1e048bf83de0e9c76148af840a3d4244ec1ef1de1225e1a0840b075e1b62436c80317da1df40838c4310a710847c248458d7a1cfc7dd4839806a1bea416c12f1d5d205e2b88cac9007047475c4801812e04023f8cca1200a1ede1db80808acf3d6439142e785ce3bea2b0c567071a15823d0d0111b663d22382c09701f11bf61a180411d3d1bee1d78c868c2b02346bf45f78cc61bfc18882f88b4f17cc8098f988b1716b42fa85310c250ca60ce855309910c9616785370c250a8e2d384f3051a172a0a1c0cd0285052e1cc8387003e0e3c3db814b054620b419288c30652205c113821d10da152441c868703ae214c37e8195119615946e38555118e14d469d445b84aa0652194c2a3003e06c40c843258546052c00f8c8b03290a8e0a587b7044a21b415188c71ae6214c19282b3056e21143f88c8b014a02ac80688c2864b1edc112886d043220e41808223102e0a1419288c30d0e0c8c38986eb0bed0c963db82230296007c6458192854f1dc42be42a38f6e0894436821910720c041118817050a052c34082a306461c4c37d87830f9a230c645832485471edc112886d0446205c14282191072052c15c82cb10a6211437e8c8b1196230c6fd8ff70bed052e3db86670296214c37e88cb054e35cc4638223044a086440b886d10721a841428199060a37ec3ce87a10dd636b415182b10b16138c0d942a78296214c1948dab10da20b444e883900c6364446382cf054e200437e88cb0cce116c422827f06461c3c3cb8dfa88b7052c42983291b56007c22d81908653052c42986fd1196199c158833510da0c141948dc7118e116c40b828506461c3c3cb8f9b0a9e185418982130aa206ac45f461586520cd4115845b8296214c6e386fd0d4216f40e48ffc8653052c42986fd11961edc19a886d060a0ac4333884504fe0c8c389870f0df61e5c194821d107215547d2858104910ca643686fd11960c14333884504fe0c8c38986fb00c609242d888c70bfe0abc189822a82971edc0a5886d044a20b410f83288297052c00f8191105a1edc10e832983ae20e20a5c7b70296116c19487130df61e0c3758705118e17d4388874f0cce088c10c881710720a140cc87cd11861a4c4578615112e16ec7fc84e31ffa0c9619288448f9b169427a85ca8e0b1a3446182890bef088c10c8817107213d40cc81b288b70ae415982b7118e21143f8868f0d1a0294457901511850ca617f866705450c962d882488547088c1918285102d052e3db86671196116c3d08dad0f361c14190814b0fe2057445786a305e20ca20a5c2ff056e0a8c19280e9050e200c0a587cc88b7402410c88388653018c6c888530bee)) (q (ReplayFast.packedGroup 6 0x5f4014501d852209f280dc7191d51002e0058f4aa03302641f0501789261de620a87788bc7168c25f85e2a02b1564285501184a202d2806cf6d0df5402639e8daa8bc709f469f85e30a15072e30781090871039607281ca8ecf0d343b38538a00b04bc7f04ffd8b8a0f827fdc3e308f611c27fbc3e510fd198e18886629fcf011c02480d303623f8a7d8c3e31f593e9610285608c0b18141564f9989ae0d8a7c5c73d0e36273c39f86bd0e761c941d38fad07f2258a7c2c02d1f030e9c7d54f7d82fa12927bdc3d11fc514b61a4852d08693d8601180b29ebf02cc7acc02303291d5e3ab87630ed13d4639e83d11d0f1c6c4e740e381c63a1a79fc65109221a9279cc2cb0f413cce11f824303253c96122823f01613c2e11f82430b22167c26181929e133f845ec41e1801600047c581e09e07036c04a80d08e03103c08487009ddb008c0c74dff820637fa767c25505e9026e04d81009d7f13446ca4eb9812e045c0564ea3883603f2400c42110013a7e20d8f329d2308fc12181949d0707141288196924b33f407f809d1e19248e49184e9124935be6b7806c9cd7103c08384389c93065c11f8121032205ec0be878f0b460f747ae4e4384aa047c70d4e1f86860dac3da4e1b86660bf2631c383072a152a620cc41020a042c6314c419882041c64b43c987920f8270cc06d1b960d2a708c47f091a2f02702c33903a208ca5cdc3a707522e6a11ac1fb046937ae2eb83629bc30d9c02d4c7f873a31fa6dfc39d0a8a0e5422341df86fe077a6a0c0351a8136a620886d89b13102c28c8f3898fb071463e4d61847e090417d4cfd848a090407f404b832e06540d88023015a02cc06983d100963a144e74cad87ae283a655c86d13351c26036870905b5072e0e580569943025c08b8ca0994f025c650c255016532662128f02992304ec37e8e88990b009c0c74c7d849a065a5f6c2f5169304441574b3b8bb2033413e4b318bae3e02597c1eb04512c2635486b895d30e7431c81271be52afe44b873a957b0d346f58daa9527032454945a78cda169a211c10d08452a9e0f58ffa95430a146c44a9f876e3d7a2fbcdbb0bed0c962d68324929b0eb467e47f3820e1fca15ec94d05792a361ce8f7a88df0efc23746d383ee1b4a3d0c2830f4128f62078fe68867040c21947cd9aea3c9232ac4950ca9004633d87cc801f00440074a3187663a42512c03f1d9d1cae0fb872a8653139419441f9811a07e2228c3b308a124de2dd8936943b125c7854a1b827a3a8a3b4c4e70ed101e61cf8078918f1a644034823818a3742359c5231c311ab62ec8dbe83cf16e46d441df871a152a03dc07b03f6208c463802f0d5a129c0f3833f047a08ec0ef8a3c8d5b286c411807b118e00bc19f86b31da608dc1dc81e7147a082c01986ac8d670e7458486b31649286e25e807b03920df20f3ca1b0a3a08dc1ca851300f618e41ce802f047208ec10581e70de61ac438e86c91f52040c75f844e943701ec439c639073a07ec2a54823838e01ec0fd81188d67151c317857b16610df612a8196846b18e42a341df80661aca08cc08f066608ca03dc1df06fa0464439839d00f600bc19f823d047607ac03486c90d821ac435486d5104600cc2898237144a08d451841df83ee077a411c5190da908d6031841b1d05077e50e839d023208d411c837d03be286c11b851d077a3f5c7698a0d0c66188425c8e5d1e3a018c15681eb1045286e0178239047607ac28c80691ac207920efc02f046a08e411d8a1b03d601a436486b103be082c54646ad847a08ec35686d10105287608c88c7143a00bc11a81eb00d21b2435886d50a322a3670f823690e7231c017833f047a08ec51e80330d521b040f580688da70e740e984bd032e3bd40c8817b02fa151c316887300321b4a439c36509c21b76645850a8da72ba402e437d805e0cfc11e823b006e1aa43608e43023200bc19f823d047600dc35686f30d521c641be839d0da6144c36ac239047607ac0f246d3805e3b521becabd118e2c2208cc1f7118e2a9c03d8a8d0836018c1ce802f047208ec1be8a9f1e3a08dc1dc85190416079c35886d502323cfc73a437d873a0cfc11e823b006e1ab437986d3094e0df2369c239047615247698513154208da1bec33f047a08ec01b86b280f700bc19f823d047201ec082887315560edc099841101ee1b7436386d306fa01a40ec8f1890e7231c03d8105154e0e740818415092637cc224862d07a22afc1d280f5875a123c6f6407b867e08f411c823b10e63ea436486c10d62355407780f500f60dec0f34b198836044c2264ae9900e144255ec23b005e0cfc11e803700261c9c354873b0e320ecc1a58f3d1f652a8610581e695330f444cd4a93818a0fa47024a378d723d82463c02f169a38c4463810b020e040c5498aa101be025c6f048c7820e040c017833f047a08ec54c86a90d721c6439d8e8b085e3ecc54988c7146d2a660178033169a28da4cdc0df1a7921ce11e823b005e3df47d4437790e6157a11bc23716310b7e24f84fb1a8908de5f68b2f046e0b7c53e83ad06ee1b0438c873b13362a640908ac115d200bc7d48105157a3a2c1a683d10a66112c31c8b489337106c7c2899b16752b0623d83c086ef0ddc5744a1f892611221bbcd5517da2cbc16f8a7d047a08e411d833f005e1aa40188033148a) (ReplayFast.packedGroup 6 0x34c6f88baf147628e45248b358ad62eb2593c173201e112a590c41b1fb22c9a58ecbaf163a2c8468f820d1c1923961b481c915420e945998b3509fa133c1ac856b141e0f446ec8d3d0242316c08288e4966b072436ec6af141e129c1e886dc9667138c0178baf163a2c84706820d0d5e283c68f84a707a2133c36ec6dd1fc52c9e090806308363abc04b8c909493036407081c91ce2133c3b7878f0f1a36522efc369039201fc017833f0bbe034c03483ad0d821b142b686af141e37a429485790db21af425383d108f610245988e95149240cc5e580e101b21dbc0908e0908912a861998aa08bbf072403f802f00d20eb436286af141e37a438e84a707a211ec2ef8c8b1ef52c962538f128bbf142c1ac85de86fb174c2ea86a485b7037c04781c7058b3a4c592805e83c307cc1be407f80fe023c16d833d005e071c77b823103d207cc10281e1074a0b1419e802f1dee07a40f983a5011e071c118820503ba32ac62b42c58956145c1a687670e421c8c35886cb05892c9601e8366948f07bc706420d877200cc36086c51ab21af40408083041a011a060c0c102e514ce1078ea480ff0b6c2998edd00fd1d663ac844a80ff07bc656807e94672a9c62b476f9ce2366a03fc02f1752341470680330d821b146ac86bd008e0124069828b00fe377468b407f892e0cf4333854f024205b4097807f0afe081c7fc876e818303040b747598eb21a9a3c8c1f31c8514ce16d8791146615dc19e85330ada2f12519c2db0f2200bc2bb8a32948b082c0054a3380d21b1435e86c11ab20eb42b68237178a2d0c7da479183de1e4450783d1067e00bc03486c10d5e393c39e86d508120eb429483c10d8a1af46ac85770016081410382091466287424b81211cfa11241c285650ca233bc5dd8e9f1b522dba519c0330102011c097845701721d745998b350f151e4601780691c9e1cf436286bd0d8235641d68577067e0f0450786af0daa10a45d98b25164e3ed235ac08f00b1078610281e080b30d9401e80588b0f0ee4256c20b09531e4403443a399320402005c3ad00d21b2436086b11ab2002a16dc1ef074639ec16d44138da20f163948a308017002c04142db85b60e8c5198a0f07a2287401780690d82356436486b1078a2eb41058f4b07723b9a1e2c02f00d21b0435784a9095a0cfc2b686d5170614c450783c5148a291c01780690d921c2c8128bbf10a62dcc20981050542161c35a8fc49bff1dcc67786a29b67143426284509467125c19e8e55039228cc119822b040a1abc50781e1094e0f4451d8e831c9128ce35981c9067a07cc51982311b6608140f083a494671acc24b833d1caa072401782190d5e01a450784a70d820f4459890370e4a0da4288850d098a11445198121204239742248e7d0d1a40a26d9c497067a395401782311ce2081410781e1147628e428b81dd1cba38ac5b543a383de0b6c1d14b0f84d2084a585c12f02dd0e8e0e4833d1b66023c75682050746156c77b81f303c20e9465681e1005e3424673851503ba314c54c834b0e421c6439186b11ab21c9436581e31f9228c4036829f025e37fc681455b86ca3fb21d1c33d1dee07cc7568205011e019429383a3039239c410781e1195a2c2c5878d5700ae3a7400a801b0bca0a74129818d202a142c350855b1f4e190a0f0c02f075a01a435786c90d821b1429486b11ab21c740f080829b67396481d802f067e0eb403486af141e15b46f486c1176e10a46d94e5983920cf472c903b995a2e9272cc02f067e0eb40348de90d5e283c3608529094e1b645988409085228fc01780690d821c941d68de908f6283c81283f517623f6c32883bf01962e6435284cf07ce178472c5035805e2c32715c1131fb209f471585e50c0e40d425387669c33355c74e4b0d87ae042c70c4aa183e608ca162c1e3058a01b24dfc2511d391996332816c85b726fc0f782da8dab0eb46d942db806600bc70686c50d7a011c06980491c9e1cf4364870b0d62283c1e886af094e199c07885171fce34f41238255074a1b541eb8b0d18a6035408281dd05422a8416d4dd987ae342257ec4bf0b86065a4dfc1ef137d14ce01981e9005e2bf4102822b036201242998eaa95fb00bc1d68d830a66376257cc2110ca615824dfc02f00d2283c81d833d092e00bc03486c11ab21b1435e8033008e034c02481b1207a1abc2538a0f07a240dc19e84970d82356406981b1207a2cc41e88e4f0e7a1c9472a80450cce0da4288850d0bca1314724845101e22be457e840301aa276455089bea07b05c4118812f040a01fa81dc3d1143a125c19e8090a07304bc0b6420d81720c1c106878a812300bc36286bd0066011c0698e4f0e7a1b0404880f188063eca048c03307a235546ac83a52072048469e816d015e316c0978091020a03c281cc033077202040978e3ca06f07245988497067a39541de84cf0a1617947248e090ac615841ca868d2061392624b82190422392430e9020a06b405435241dd854204140ee8ee08fd300cc35d86cf1c06360c0d887e8834b06a40d2503387ae2ee2818c02f088e11341e881031c3140be20d811b08993ae612a8eb89ef700bc1a68e8b094e3dea816c4a71e2140ae2499020a0530e142b2502785420772812c3a9090637a2811c3a71bd13a8e0898ea285c30c341708772a0430484225501f868e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0455b83191c9e1c6c033834d0206329e2538ddb03222a9406980d902f637dc7448205065a08aa648c57304512f1e38c87231ab21afc45744a1894209540f4800b005e047c7218e990c5e18e45e38ba91a0a324476e81b10d763cbc38d81070696315c1e88ca6978f047c12a802f1d4a129c1a687230e3a1afc39f8fb3178e3b760178c910362282a752c04b169a2eca74cc1e9005e2f0c59e8b3f1a2a012c1d684a71e9e0c62250c1e9005e09540e48197097a12fc0c784a100463654005811f1c860ccc17980b30bfe32445218bab0b462d341ee8bb49cf73a541d68fb30102034c72cc47b20712f1e5d9848d178d22be50588af1b052c2e1d68fb3010a11ec585442b8856076436c45958b2a0f82729c48d0d8e1bd47354e49840a06c41154b098e7627320edc03300921afc71a8b0901d6076c39c4463877210440998462961300cc71a804901ce2c22715c4c51f49339e1eb8ce69c4f322c2f585b903253806188856483c7354c0f14df987ea3f6a6edc34d0696129c1e88efc9a7b083c69e4d9b87660f0208bc1171ce9365e2eb85d30a1d161e01785869b2b08fc121818e866b0cd46464d3d842209f269cc34d0696129c1e88d109a2f357c2a984509a2307cc12a812b1ebd32b65988cac9a07359c2f585bb089d232e04b88ca995b064c655c23f2039324601781e104aa3f0c2538023069a02b439180d30d7e3a5263ec25503c23f0c011817d1b0202ca5e2c4110db503be1eb8b98801b04141508faf001a03ba5d1c69919152cd619a822a9667100c6f44b1f81a63ae258ec33d1d592c46085810518a502462b68090961b36240858ee0948b289c0ee8a2a9467362480d46ef821a1bba4b0c1f318f91abe1998e0083cb0edc36c40c183e608aa048c5690ad6346203fc0c104f901363c683eb06c5002e048807f03de01340f28a450d5e346428b82290a4e00bc19f83ad00d2002c5078de90d8208141e8847b0db210242148d2b02423ef473e8449070a15942fc8cef0c7a3a7c2db8c69020a0a8420089608d5f07942bc8b1d0d5e129c0178579148a07945868103021a01b4362871d06960f445198ba9011e037c0e386f31eae08fc1288e711cda2ad45e28a96946700bc081806d0d8a1c741a583d10d7a07940868579006628cc7f34b0d8af229140f28b0d1752023c06f81c70de6005c01d8039015a08fc7388b111d112c360178df1141e034c1e880b51a7a28ce1238a33074929160178b0d1a72291468c4b1d8c160e92586c5790ad6345a379c08f1c4d0796017833303e6047c12a8e1b05e6181c14f85170ece129c0ca802302ea02cc0f283d11d321bca582ce131d252a560198df8949317542b049bf881610d2048c1ef0121239639d873f1ab21af47db46dd84aa177a18cc6bb0d9e3eda048c6af094e07240f08319011e01fc048802f00d20724727873d141e26fc6f880d30dba03c459946dd805e283c4df8df101a607242bc88e50dba0da4267856b1bb126fe81985790dab0f5c5d2409183920c640178a0f07a21abc253808f00fe02440cb8c8b0a22142c1b484cf0daa37c4069893582423bf236ac08f126a2ebc2b68bca81230c6401780691c9e1cf4507808f09c601fc10c86d51be2024407889bf1639024603f831904321b540198225005e01a450786af067e15e44df80910926054c2b585291a222a7c7f08c5a937f00bc36a8df101a6072450783d10d5e129c047852714920ef42678e09137e142c2b1815d072a1494729903094930da447249bf877a133c704850b0ac60e542928e53089d1b5601780691c9e1cf43608a0f07a21abc047833f126a2ebc81283ad0ada0f0436a812117822f2c23d8409077e1e642248e09174524d60e48a0f07a21abc253808f0af204844df816301c2112c6b3850b126a14424dfc8e50dba24d659a8368863307bc18c47e99c9e1c6c033834b02060f4473346fb9c1a393c3f446ef812e3a222efc9351f850c660e48aa100fe177c2ad86fb137e07240178a490dde2a84114832d0462081418c83131d46002c0ee8c5c949315e455083a5005e048406f8e6700ae0f4400b803b06961c8c3658a4900da04142b58c5a937f26fc0e48aa1005e15e41d2855b0df639c458287230d9601b4081810501be015c00b803b015a292411f8251152a3a72582c1c9154200bc2ad86fb06960f4454cc1211ccd26fe0e48aa10ab61bec73886ef805e376c0e4855b005e0d341a584a716621bbc58f80df137e3dea377c02f00d20eb43608de90e4a11ec1fa8fdb160a1bba37dc02f192215e41d2860b161a00bc673803715320d2c38c87230e4a1b2c37d806d1a0604144298c52953300bc54c8c53020a2f12648c02f04522c340178d0b19ee321e03483ad006e1b046f48a0f0e4a3cf25e2c06d0d921c2c0ee82a1040a3d0c16e4b439f2a1592593ce131ded292606f8121015a094451dc41b0c8a3f822efc1ef0bbe01fc0178a491476034c6f88517175e03840e4802f15420e9430590350ece2e942538121164e144251dc5df14751d563aa8450966b133c59a4b3389c600bc5d78b33163a3834678854f0766365a593cc8b0bd6064c2dd8f609493177c0e4807f0a4e0eb46f486af141e23dc298847b094e0f440f9891b0a2219044038121164d28ee0e4807f11cb00bc6ed834d1ef6129c64345df80fe00bc1b485df11ca) (ReplayFast.packedGroup 6 0x12c449801301cf246427789148027138c09081e90096224c073805700260d32073c2271f8d004e271812103d2012c4498e9100660eb402b8013036206ec5058e3509ca1ae435e857109de04bc6ac873f13ba28147d989a5156e0b342eb847b193a32a43bc878e80270d2c1e881e91d0600cc090833f126a064455289db01a605d40bd8be311ba0b3454a86bb187e039c00940f589c6002c017811f04d231f40d880f506322eac2508d068633047c005802f1a721c8c35f8edd175503d6271811f04d20954199800b005e03d418c8357969a2ed218cc05718e2012a07ac4e3023e09a47218631075a0ccc08f800b005e03d4253834d0e3a015c39f89cd179103d612a804b1a222f241e880f484d3071c63e4235881e10ea10ac34d094e151a0e1c3ad139905de11580e184d2038206ac39d0a8e318c554844c816f282c10281b101dd01ee0f583a480db07ac5c0405780661c64391871d1ab21afc39f8e7a806301ec018806d016e283c18c802f01be0eb43858de9169a11ec0478cf3091e120c2c3803d1a5634846948057067a19447cf40b790da071c06a406d80f600bc592803100f601b401780690d8a1c7405b83ad143a37a42448bb2816f2ea47548d0480db00c403d80b7141e0f440908235073a287c01780690d8228ec5468abb1a1a0e944af8c56806301b403d802f02ee2c940e98b31011e074c06f80570062156c0178069141e1b041e88d591e4a384c75682051abe020c1d68ce682ef02dc369806c81c3099c109406d80da02dc03d80e1141e1b540178df1141e383436086c50d7a1c741a684a714160a2c0d88725001605dc1b48db319cd05de2d98e0d0d8235646ee8dd90a3a381c10281771ab903be11581670459038603680b700f61c2c50e8357038600bc03486c50e3a0d342538547075a37a423d8e4f0e7a1b046ac8a0f01de038419e837d0d4e1a8c2f285e119de24942a28645040a086410a8085161604bc086817106b2291406c876e924b0e5428e8359021a2492322c3831c120d642a1c097099b043407f41c386ae00bc03486c50e3a0d342538a0f075a37a40e181f71bfa3b4c1ac8097021a25020e8ce111762121c5dc41c38a860e0c07780e1067a13341158e09038607441ac8097021a19121acc02f169a0d641058bb69547008c72b81570165133601780690d8235641d68205010a04bc7578b4d06b300bc5b681dd16f50d5e01780690d8a1c741a684a7141e0eb46f4878b01c3123c819406d80f600bc592807b016e2ae40178a3b160a0e9403686c10d8a356438e834b07a20724070406d805e3834036810516d50386598812101c2142c2888369099a133c1ac835716262a8c1cb83951e012a8e1ce8f21089e18845514b139472377458d4b05816e0484546807b073a283c1e88a1f15770eb46f48a0f005e4094201848f1be22f021bac37306ea38da55cc02f00d240b411a4ab384f6084a50fc4150242287a54cc02f021635bc3068e1c94770e7474f8fe1062a28ea4a0c0fb01fe04ec4a04a3b846a250615487730a42151246ec121012e28ea403c3a71ee903860908a8d073a3e0c07088071ef2340a3c5c1fb12b108261ca844e816f01ec05b820900161e2c68a48cb81be2c123c5c209001600bc1d68b4d204a37a45078d271a5e11ec201840107a240ac04780df11ba403c73c470b805e321a16ec30d0461082610482dc8b0f14642c342dd941e074c005802f07ae341c03483ad0d8237a439283f5011e3f6c2ad8cf48413283c0e983d101ab023c54c40b780f6002c017833f01aa2cf459f8bc31be2383401986c10d8a283c35e871d14160d3414585b302ee1aa46ae80b7040e1e2a06ac07b01aa0724005802f175601a4362871d069a129c0f08b81141e0f4401780691c9e1cf4364870b075a37a41eb9025139a2ed45de902b10a6048421786071b222dc40ee82a1040e08244a08da105b903560e4800b005e37c470680d30d8a1c747bd8255005e383436286bd1416393c39e871d141e00cc6f88ab3080603544658fb318b22c5c58983a503ba06643c5c2090f152876507802f1be20eb4599442f941e10bc5da83d1091e40945e48bbd143a214c7e94ab7875a3ecc72c808095673aa42018fb31a0d2abe34089d88c8b191473a407b83d601ea554c1031ffd1fa650584a71d5512865058e851d5110ae6fe8f90879f3244652431987ae341203dc07b06320b6a162c0df05890c660f481d306320e941d6802f011e037c1168057040a00c404187e90d9d0c660e981e90231076e25e81e080f707a4005802f067e12841d2807b19462dfc55a8ab1155e2acc1d683191c9e1c6c033834d0206129c6fe83cf0362076c71a8f3b18790f3e653834c80f712840e483a503d200bc55b84bd12e23b6403d83cf024210aa1e7c1e9097a06440be8027003e2bf46fe8aa5032e36541d283cf08572d345bd407b839207a41d28ab7097a06440bd897115fa2cc476c83ad1b2a00bc554807b0206019c36086c51ab21af46c188af040a056c115407b83d212f40c8817d004e007c6fe8aa5032e01ec6ca83a5005e0f3c6ed872308563b32554c78f15720cb4119442b875a0cfc38c871d0e36356439f83191b063ecc2158aa89573034c0b090011bed0f3e5988c7f151a0f741e78c8b0a22142c1ac8368956f0eb40f481c91b2a002c0178abb1572)) (q (ReplayFast.packedGroup 6 0xeb419d8be70df607a464644ad83de12b24d8c9b1136a0fdc4d94aa981be047c0b44a9b991602b2547c7951fb52866099846080b7006402d47318d0e1cc24f5c66f0cee19ac4f547318d022862338c6690ce2279a24ec49d0e6128fe80683c0947b120c1e08f6d146128b63168f149457318c226495b8842018c1a18c4292af00f41b082df00b5255636787271a2d252e09e8fb8924f125475048ff86860d9c3da47f38c5e3e5a3dbc1070ef91d5e1ce88fe8947069c25184dc88c30edc1f284611fb517ae14b85b90d3a17aa378c67d1e711ac62e7849b0ead168604b80e300c61654252893f1cda168405480db04fa07040bd81930052171438345a1812e24fc78b8eb907c20f2c7f245958b121652252c5a10b220f8215ec94b057a12944aa82b512ad129616382bb12b511be23784a513ca19dc50944a58cea1a2c4f6446f8d0e1a1433789e8879f147c2524375845215ec1e742f7882a032c6e9875c84870e743168f9682e3041c03340ed80661eda042c5bb0bd50036001800b001a000c2b68aea801b000c005800d000615e4579400d8006002c00680850e7a2a3c53b8b1b15aa36ac56d40858006002c1228243151d0036001800b02e207bc1d680ed0d9e1cf47d9847b05e61b2436086b11aaa0dd40408085001a002401982050fe62c7451f82f714550dd62d08271025e04cc56d865108de11cc26783f085e70eb407686cf0a2e07bc739806b000a0004003808101d203ac70b8fae8487393c1d681ef1ce601ac00381030de103b67278e73000e03b20b8c003001615dc56e4057823e05c2009ce2f023a28f2001c0570026000c30a8a548247048c78d400380ae004c120823f000607a40f58a9b160a2aec19982f3145a2b5417a892702060444015860715e6019c7298a8e8007015c00180690d921b0472786b11aaa1cf40b58a2d04862b546d58adb16362a3c0838a3d023e2a6c15083751f7528f62c885a1047e09141f080b2848708fc1228121015a034c6f84003847e0914001802b145a037c0568103023e0484086806b15362b545478a3d0d8101f61d68d8280af004c02b8243047e07dc0ca40578026015c5548ae280af004c0fb801305e6015c19e84bd094e2b8c0178b05069a1c8c365806903d628ac558857b00f9015e00982f3094e2b8c0178241047e2c141a689f7057a015c5154b3389c600c2179c241047e0ccc0fd82f2957707ec55d4b1b884209041228b3296170efc7114ae38c2a08fc54a8a7115c615ec5434ae38c2a07dc1d68b05144200cc016823f152a29c41ac8083040a090c19e822b0362012435d871b16152a560fb81c9097a065a53bc1131529290628e839d1f2505ae2c885a1047e091406f80ad1e4a04841f04013847e09140098a4102d629dc08e8d6c82d709a4571401395c601140b5801314ed05c6120823f066607cc179416b811a2b8c1d6803316361c64391871d1ab21afc39f80811fa20f0409780d308f605c40b5833d024a2cf258dcae3139e0f4408e8fca924f090411f81fb163523ce49384eb11e523c627484f511e12cf65a5848d16592cce09e8100929b1cf439d8e4f1ab22532592c51d10e52c8601789f700d2040c7de437386e61d2a58bc1f5162d2aee0958aba963718bc17a4b0583ee2c1258bc1c91b292c4e0168b4c961b0ff41e048af80560eb436086c51ab21af44574b0b869a129c0ca4b05838e365255dc6391ac12ae61ce8f1c84ff09fc1598da30ee92ade1d383c11ece1cea54ac41b19f928f66aa8a3c949b07ac5864a4b873a3d543198546948b07cc31c8970948707cc7674a3b9dae113a50ec5c70b45094e12984bf032d27760ed81eb16ed276e2b68b6092d715c45c744bb8ae62d9225ac4bb0969137e26f86df063125465988f0c928715cc5fe49418ae22fda49ac02b04aa00d473080470362034c2ef41db8392076a19ac1f3066919161ce8644924b129c6df49158c5a151a397c72f107123866ca81f71e1511962bb8cdc87630ec4323848507ca11923bbc9ff0eee27d246eca4d149609f2436c57b1869163e2c78db88ef30cf424b81728e1700bc38d82148dab18b40ef46458c7240ba31bc6250c6d166e2c9859a8b0f047c2adc25505e512861ee8099015d01b612a806c885f0e7471443598d9e1b4438d86bd06af3acc1a643199b0a0642134c031002603d627182da8097012c082810b18c1012e61f81071929004e018801301ea09a4005804b005e01a4362871d06322eac7548d06863300bc03486c50e3a0d3400584f11e5e0d5a025c319009509a60058269005e002c03486c50e3a0d34271812106b204141b888e112a2088c278894286b300bc03486c50e3a0d3435e86c10e4a13c42728a0b08a2290c5208b7102ea2e7a18cc02f00d21b1438e834d1c9e1cf435e8fb309e2282c2174269970228741d2417582422c8207ac03103e603d208ac1c5037609f2036c34d0696129c1e88f5e802700c427182db0025012e72083a4802700c400981e901ea01ea009c1e901ea00bc0098b4d001607ac64a401382420eb40f484e3001600bc19f8371002627dc0338dcd11c2129c7278fbd022a3a0c39e85ed1f6610044b5401389c60dc40f480f5001601b409083ad03d203d4005802f0066004c253834d0e321c7402b8d590e7e0cf404089cd025e01f47f0810518d5004e09081e909c6) (ReplayFast.packedGroup 6 0x8260a6870483530e14104414b874a34140848c5681230964054823f013e05941968161067a052c2ec8ff5022a32ac0bd86fd0fe234740d48599045a07dc048863d2041052e1498161067a322c28780a51d6e059406f814d065a027c02781a1015208fc21281f7029640842178621082e37f47688a73156a07ac4d8414b83ee143c3828eb7029605ec70f81bb03223cac0d4822c8297052c655859b168e2ca454b8a730c7e041c42d442582c20cf4645850f034202940a687051d6e0cb404f804f0e1219040488217043620c46558b29152e29cc0838424906305ec0d48191203e130a048c33d0c820584645850f034202940a6870502ca037c196804f0152034c41888fd0bae32ac4c8809107120e4c2b248319d6e08fc2ea8115045a07a447d898f17ae2fa4084883091fb143c2b080919d6e02447ea88fb806234cc5c747098526058419e8c8b0a1e0684052814d0e0a3adc0b280df065a027c02780a90642091c11f90211cfa18f42c985970832166c2fc811509861124238817b0dfa0e040c88b41132207a410b8561012200c40158c7711e62674384409198560244616450f83921444287818d030608b2479cc4b18ee04145fb48f1897a1442477c8ef1c9626ca477c60d0c16333242dc85b0cfe19ac4bc485b92fe1a144bb483192ca25b42168968809f138c4498161009d1fde3fb84f509d2251a3fbc94909d625f23eec7dd1062216c16087f6829717541888caa809f052c491822d14060634477804e8297013c491818311e1013e491804f0306052c4ca4183861e175c0d58caa8297013c49184e3052608fc47985d71a7a35da027c1a11212013c47d81d711f9013e4918a03030606340a588c51f8e26544c887f1009e0d6c02149238316089c5018293047e0cb46a7892294070a4c11f8a03038e0cb46a78a0509c60dc2502c4e509de28124cbc4a709de265a50bc1ed17bd280e2538fc709c6280606f83709333280c2748a009323069c4c84997903a13c44624995932a26644cb8a16973b0a4c11f83430f1a1fc25a0cbbb17521b945ce4991835a1fc232ec60f0cb9263e60d82691995254e4a9898f09d628024c7c98f12a713942788990884b2ca45398b41156a07c43078952834305340ac830d034239d46c541a187160e44212419f852608fc13e81a1033e1fc25e1c1331edd2e167b68fda9703037c2114b7f881e391c73547538aee26ca212c38308490f161ca80ca87630ec41e2875296fb00c45f44b4b805a3c4470646fb806e0ecc37d4b3f8bce35d42db8544967b0eb438c871d1ab21c9439f8b1b9ea63f6c22c83c08cbb0e942bb865c962b023c06f81c700bf0d9c02f465d98ee002c5f446018c0219721b9c3d706e63eaa38ac39d082a18b43ab844d07a21c52558c33f1b112abe2b68b82935f0e147c649a3852e340a1b6c34306d926761508c4a88d311a41f9443d87ae1d2421e459d8b3a16341f0499789d6265a4cac4f509d213bc4ca44ff89fe370a2bfc5510afd1dc62aa857f8c9215fc3a0c7710f3d0c4e11482a118d10b766c5831305b910966c582a9012e109455742d39baa393c169873d1b351c560818dd48de300ac7648450886f122421b86f50e823eca07cc0f9156118663cc82d9872a2782169ca3d0d810b36166861905b20b4c4e34619859a26bc16b899c859b0b3416882c91345185e34082b906461c542c5458189e61bc2195c6170b021862193c5cf050a066c6c3425b8656096c19349c185aa0b0c4e049c3856a0b3c16389c28ce319cc3384a2d873a28b20dfc1bf1d7d0cc60f98330947f124c51f4077897201da575c0971e81094e0e68252883b10747964ae38282405a56ec0391e052b6e2dd83c8879b07dc4b84011851a0042064c0c907992b560018b1481770ecc05d4ac382563fba558c11f15852abe0318f308f0b0df43c24aad872a3d12555c6bd0e3a0d5a4fecaaf13f91dde1f28776936726cc63c4461826610442418460900f00ac403877c947f10547d04a3d8e4a37e2087c08d021e3ada4d9c26910062faa457c0370ca20efc37dc5650abe08142628e0e8dcb0eb451e43cf875e00d42418a3e863f393c77f411d8cb60cb418f408990a630da034cc75074a04740448c9f00d22f9c2bb857b193a08a428e83ad079e324c3168ee90486129c0f48b20879f0e940348b8517cd098e36086c50e4a1c7422884e506990476034803117cd02261d2806917ce15c40188c7480d301a408e808882fb00ac403407782fa13541e740698df632740fb8069115e0e945f38b7d00561bec64e807700660eb45558aad156226cc39e873b0e7e393c6ac86bd1b0602047018047060e066405c828b04c61b9409b817119262aec11483ad0af63eda4d9c3a516fa01a44578be70df632745588077075a26cc1148abb1f76324a55dc62d18c628b2558c3ad0206056c3be8f2f0d8206c46ac90011b0526ce0e183a48df71bec5f388af811a01a237dc00b18e901a65be806918ea01dc64e83a5075a00b40058be7073e3eac6494077874a0eb41ce83a119262f9c63a802b1f5501a663a807719362df437d806903d20e9401683ad00660d646ee8c9f1da62f1c638407796fa01a40f483a509c631d40168031169a2f9c03b8c9280d31bec5be833b17ce0e94015806903ee22ba37dc3a5193a15e4114833d16fa32741d285771936))) (q (q (ReplayFast.packedGroup 6 0x251a47fc34318160e441c48b3d11c630a23dac8ff06860da43da48ff91fe006c06f8e7693770d0c1b349b790ee211c159885c936322041fa8403133b21fc7fa87c49333264445483f90fa526461fb84050f9125be335887692db018c20d8ab892b7124c73c4933848a3c8a476c4470156113205ac0b5203202b22efc2550402047c2ef41c3897a2fdc25c84c1094e30440e18c1b07ae0d2438e873f1d85070e5398a711cba04845168c2f11da1c7439f81c291db0484539834d069200b41e88b5f01be25b2122c245013a3b4204dc13901351e1e1f7895b07e11d963328d930abd1d6e2eb85d313251ce634d87408c87190c47645858b0a26ec33789b68c8713d448c45858cea1a144de453783ee130a264c33f0e71097e24d87650e66097c26444f38bf216dc346863c895f1114763442d8cfe10b2192c5370b5a13cc15187870f021d6c3a784af0b0a0c922d5c5ff0c85092e37c824a885b10b419544018d020c8a1cbc53f1cbd029e50380a7139627fc4c889ff080202a44f940a7940e27fc4ef8689014e16ac14482490df20e5a053c2c912de101c2008933014e27ca4c8c4071265263e1808322925f066c0db47598f1a0d8a06cc0d9009519962af81ab0ac9160e25184dd068e00a2259c51d0abd12c61ee83df1c89127e2588583096505ce0b98b6a883318bc12a82011f1d05ce4c7817316da042c5b38255040210645ba862f1f1d10662bd81db16dd05ce081899116de05cc2bb8b7082e728a4513839d13322dd424b833d145a2aec546892f0c5a0e2c1ca84150832397424f87590cca158c10c8172933315ec5b7499196662da24c7cb7100162da225ac4b51459199624b86a30eb2199225ac4b5151926162ec85d706b925fe00589b292fb3b1404049779426285433e89e88a7714ec29e839a92db3c9472e839d09423c1422749658402116a4a3c9230a9524c62e083e0924f186c31387069247188c31a87068aaf3e9c70a419d833a155c26443b588160ed47c348c38e3e1c7437a873f118610d20bcc7470e0605e421c49098816079247ec3ad169a3eec0008f7085b30efc38c82d911c50db628a83ad03de082c254800500020db47a543659bba1b4401580331555017601e836500b923ee20d88e7812e3c7a471c7190e3a1e6439f847b1b35237604c88dc91c30f9c1b148dd825609541ee80b290b70e547908f348e2b124438a4831805a3aac50544d78082135c1b047f1894e3ba23f4c33f146514be207810709120d041e0873d1c9e1d1c381806b0a5e39aa3a5c02f020e103c3a547dd8d1a3e523a0c2970bd1180614b869d01090a6e2dd829a819f033c498459f8c0236ec2a5401386f611f47e0400d80ae2b34009800d14a9143e19e8926886711041f0426f887e0f8202bc057000605ac56a8a390866297c59981f704dd10ce02b861515a909be01688e11d2206c43f440578a4e015c2cf859103ea2c5c2618e9080af015c0058a5e80af0cfc0b5826f04da0994138800b0ada004c53f8a210a2e015c527874114ee237421986070c162a1c19e892714da00cc54f4433801605ac510851700ae00b4287857714e2072421947418016145c0b58a21005a015c287857714e207245278a670c1e10ce21987668027023400946c38d8602ea384c40b08fe1d32382c4890e991ade27488848b3727ac39889ee8a1f07bc0f68a4e89a7000c57d44ad847e09146b64433894e3cca1cbc71104b50db66a98fcc86a70c1c05c86b685d700cc1d686bb0e4e1cf474a8b0d06a5030e01980c285270c44330404b84aa012a0dec1bd029909ee3f287e70051082629887410af907767fc879c834b28144cc41a196da2d6c0828b7a833f0dfc1c184748307317c034414b845201a424383a4812307ac0ee407180820ef47cc404f99be00c4617404b8096029419e8c8b012201c4027409182c2029402580a911c501c62008165009602940b088e6809f0584474404b84120bac081804b02c201c2025c04b05d6052c048804f065a058404f80df06da060c55a8a97020a29ca0c1c2931956067c0d2822c829b05ec0c8404b8392040c0d08293030612f41cb8433029a1c140b08eb704f6112c005804a88972a740858ad884f709ec13b8a6b11ba042452844338392060c2e3839702ca164c25e81030152112c19e863c872f07240c1818502c20bac0a58091045a0c3c5ce80df06d1060e175823f1662060c2858191191605ec197418385d6060c0b0822c85d7040c04880a9044a08840b2832d031a3adc175844b1402037c8078b3109590bae0c681a1009e0244196814d067a0bac11080df19160e5c2698433021229ac2568c1a88670a4c5eb843311b9134e048804f14a22fa4256ccab0867142c2698368872f06840a682eb01be07a406983970216041c6998b66872f06840a682eb01be07a40698397020a34cc5b643979a662dea175c1030e09082608181a10411052e0b284ad072e0e1c08180a908920cf40a581f705d5052e0318061072e0e1c054810308920cf42568187003e005402780d30866037c287814b1766306c4c28d2a8a1f0cb410b809101be0da40c68ff1195912b61cb838700c2040c02781a1015212b422787dd02ca10cc5f2803118e512b6054809107320e5c1c381650206112419e86410e562802048c1610f660242212c3b90a2a12b220bcb7d18ed) (ReplayFast.packedGroup 6 0x218c283819282cb11140b2458580e627ca233c3450686119a222c68106f105960468073098e0de40138165088a190417782f1032a16fc227ca030c7511160b289ef06f105960b2829085571d842b58768852f16ec1f04291898e0d1c14885b910e2130a148c0271916064c6bc888c82cb0234263864105de0bc401385b7032a0d1c26185031909023603984c706f21f8c04681650fea0a4434186790ff21ff42db85f90c750a460b287f50522322c3ef42918fde009412380ad02ca1fd403987e306f2231c34087f882cb023403987e3098e0de433e86890ce61fe43f787fd1f3a17043f584050f7a1fbc0b187a4811b01cc3f18379011a1a1c3fa408d80e61f8c1bc808d0d161fba046c0730fc6023446387bd087e1fac1c88381068a0d0c681826b07e20fe43f6408d86f20e441c080250ff2113c33e87f505362a6a039c37907220e04046815f05220c4403981650926268c7ca8a0682cb01cc046815f0666131c1bc864111de1fe2039c08d02be00941c8815501f60ccc14882ab0702059c0398165132e138c2638297128e1eac3d787ad0f4e1e8c110823901d21ea4548833b85161d5214bc08d02be0ccc1c0816700e6131c10b89bc852302340b3816502aa0ccc2638379068a006c01283430522190424983ed01a2285c1c98389141a159410d8339001a1dba148c08d02be00940b28333098e0de414888ef11b619bc057860111a90a460af838102ce0e44227860113bd0236046829705220ccc26383790c8223bc45c867511b50236090808c852f02340ad81590666131c1bc8a050c82111414b88b50f96101444a42978d0a1ee2148c333098e13cc14b8381011a056c1bc8391010a111c47787ba811b131c1bc83930712009450b8a0d147208fc14880d9015e3c5c383808d0bf20214502408d932e0de426383810712023450b81c906760e4c01383430abe15942c28da5042e064251cc379098e0e040468a1706760ccc01280ad016628e414d85c10c7a17e42c2408d872600940b080ad1e2e08fc4cb84c706f2009c1c4808d149e175438382270bf2089410f8a05142e064427b8562949f322c2638379142e161619984c706f20e241c98565042e251c2c24a3986f2009405680b302ca0a6c5024a33804e0a5c7134a299cca142a513c1c9190928861878e00942f285c2bc856b1989285e661857319c126f64a387aa932f131c1bc89970aea15e4660499799b615ec66149479b1a07bc50b4827932e209a12ec04506d106e61d282a1188d06d60dc825d03692366431850113e521c6280888c90bf0094058426f8b8209ba420c3ff0f7d119e23383ec906b233c27788c08a6f17542fc8706898f00341c983811de60e4c1c08379137a251c29b854b1082131c1a28ed110e220d2420cadf0ade2bba41ac9bd06f2251c29b8835107b009c6d3883b83ce063a41ac39307020de44de89470a6e152c2ff8343068e1364263883513fe210441d88d910be1a1427488bd18ee0b040af87fc907719bc41e88590436075c41d4841919e19bc469483d8cde154440e84eb19b914de1a1834709b214dc29f85b913e62884110883d1082082c66e483d907619ec41e4a158d0a21d24a3c9bd142a251a510c3930702152c10b89f2942b0e4c1c08b3e928f0d0c4de84c7001a0e241c98a0d128e28544388764942b0e0477a494786f20e4c1c0854b13e608944ef487187260e041a38021071239342fc8db6898f26f41bc83930712251c56f84c7141a2bba263c343159217542e985d7098e233c4698673066621c24a3c00d128d284e0158e0d1c9e02ea502ca05116a19ec45c4a078ff219ec3fa4a058cfe1a1446a4a038bf227fa41ac8350cde20ba4ffc9ff0cee1a1c46c49ff90f219bc43a49f393de21dc33d887493df1a1c34088d493d31a1c45a49df8f7219ec3dd49cb820e30da4dec39307021caa491c88b07f621fa47fc7c5080e222a420c4e3068e23fc40d84f109ea230442088ce91ff0d1c27484eb09ca20744208818913b13a4275881c908316e429b44e183461382419c841057e2122413c81909ea2312161c2c3056a0ae441942c3904e0b0c43b46c390ea1f041ff886689db278439d437986f21b0c3da8393070202340478c1716ca23fc016834d09da30bc44e856d0e5630ca44ec7b5011a0de41c086c3182e0d0c605808f16ca00b447f834d09da129c5428a890726009c1c48c3513c21ae44b18a0b051606c40c882190ac6131440b872d0dae357c7a9875583320d4c37381b289db129c255857118663bd461a43798d861ed41a1808f001a09a401884e306d60de458381f7105607ac4a3822886f30de41a187b5011e1b0c01884e306d600bc1c983890ae21d542768bcb13c21c64278834c89db3bc40f484ec8eab0d0c3da808f0d8600c4271836b07260d1c1c4880f1b860874443856309ca20c45e5437986861ed404786c30062138c1b58269005e0e4c1c48cf1175e07dc2768a0b06f21ae44f08d1e89db138c0178027036232140c88da7094e222c1a684ed0ea9139e79786f109ce27da169c2d31f511b0e66383430f6a023c0468bfd15ee2bcc1c983810d86338c39581f719be0dac415857119ca3f5c4918b2e8d87331c3da808d17fa023c5ca834319761b0c44e8cde8d870d0c65d87b5011e2e540468bfd00562bd457884e30d85251e1c9838103f6)) (q (ReplayFast.packedGroup 6 0x220c43185310b5a0c147cd879b0e6e350a037c80f0492222c042888d029e199c34e869310c6223c142830500de1364443855109d6066c0ee8f9a80df09244458085111a053c34e88630d26223c18285f3101e0a14333806f08021c3c3cb8dfb0c9220dc2a88209110d01be4078085111a0924445814f0d3a218c349888f0be60c14151884309c6199c23d87b50726009c00d8389004a0d0c16782d10bde20ac13d818d00de220c28685310412159441b8555061230c48118d0085470a142d882cb1b461002042c249111600944638699010a2e8c0584249901e1ed42ed82490a22220c171888d0b56199c34782a3111e13643bf8601110d0b8e44184f507260e04303814f0cf6004429885450f1236b4281869710c616041928441108620ac42682e319dd140e44784d90a06221c2a88d36849309242dfc7b50b570de434385a982ce218a124c24910c60a360b387b48493199c407828d09ea0d1c1a28057049222342df868f111e0c142c887891b5a0c8c34489270b46187415885bf0b52210c0c685ab10560ad4426468987260e242eb8a0d1b2e2d142a888868b530ac42df82b3058e2134415853f0b5516462e585a904de21f2124c321051a176c1a383450c0e004426b86a10f021e2437c8dad088221343018d9909c21714421887d05960922219c3450b8a10ca283c3f7080a267227fc4e3068e0d0c2c885bf09fe141a341c5b70a6e09947f9467d847e170c2d146798bf216dc76d4585819a03fc1fa425b874a161412d466985661dd41d2858593661c3c2b688ba85df0bbc50a886a811b02342c2886a84df0d14137463d8b8214da283c347068a141c41385d709b216fc6ce44d9868e0d0c28184d88c031d842a887688b930d142e483e08bdf0e4c1c08545031a152a2f5c725130516d60178f368a0f227440d84f5119d098613089b68a070e4c010801b071200941a186650b06157a27fcdc3095913861a38345047e2872130c2611065135e2e985d50d41131e46287cf07fe2292256c83509ca13a446244458a061112227c347068613821fac44f0f920fd43e3444f889e0fd41fe8894889f228c2018890880f03341fdc3fb089e228c20388a887f71f2c3e983fb0f9103361c8834507120d0c1f683f1019a11d2227c3ff07fa22d21fac3f907ea1f2a08dc11b029e21da222c39307020d1c2dc81890a96130a15fc14f0cce222c4268843057e1e82130c2cb057220fa0dbc285088a1c4c220826110b206dc376801088830a142204261850a09840cd84010572215a222c7830dd600440db819b119d110617f82b908010826271814f0cce0d1c1a18d4709ee153c44182090c910e1617f82b906450c26184877084d712b4135404d84e20132046c47b011909262da824885ef0b3c4e042f18cee1cc2172c02f069901060208ff0855716dc39c429b877a135a0a7c607029d02ee01580ba841b00ac1064297876622ba135c08f11950136135804c85230e145564281873a2aea12bc49105ed05d653b817484972c147724221868e0d0c27f414f823608841bc814f0cfe21aa0a7c2210236095c042824b10f2119c433814f10ca0fe43e0422184ae0a041108a328503095c645850684af095c33d837884af046c43a837905022812125c3790496095a140c1670f71095e337866b11a9092e1bc8257052202141408c8b052e211c2da85ef0bd6092c44642978cd60de2125cd7909fa092a140c66b113d092e1bc866b1192211c40f88d1050215443b4824b0ec50a4633586751171095e08d896f06f1046e1908379023627ca0b2cd9910b9046e222811b111a14044dd411b888a0de4464811b010a227c2d9888d137635e427184fd103e2344142819b093606cc37482ab0dcd0216012829b010a378c074c34508820a5a046c585089d01ce0748073011a040c01280b3053602b208dc6810d1622e2074cc8b00e70de403989f301d2046c0398379047e170c29b89fe829f058c3d8411b811a040c0398379004a0d0c05980ad1046046c21f868710ce0fec435411b811a040c01280b301ff17041a283e081d30234081807306f2009443a82f1023610fc0598379011a01cc43a82f1087e131c07f8103004a03a405740ff8b8617fc172863c81d30bc40818391004a03fc42c82b704aa30dc074814f1009046e1a28931098e0de4046807310ea0bc4081802513fe37147ce408d82360de434382570236059404683790522110c178c68b11690a46178825784ae046c0b2808d098e0de4148844309e61616345867711790a4608d829106f1095e08d837904ae0a4634082908a0f009c41d819485e316141bc42ef8d1627a212bc5d302ca0d1c1a2863704ca359a08dc08d004e046c12b850705de0bc40ca425784ae141e039811b06f227cc3008c8b0a0d18060138e5a84af05940468073098e0de4221886b0cea1a1443c84f310e9046e0b2808d00e6131c1bc811b04ae110c2df863d10d617e4227c67510f1095e03984c706f20d1c4f985b90cd1046e0f9808d02ca046c03984c706f20d1c227860104ae19a646c84c28c0321dc1bc802705ea063c0f388750cd2353443c444f868e373c1778a2682cb023403984c706f2009c0b2860110ee190417782f1031e06542df81e7089d18061bc860700e627cc1bc84c711de181c6458073004e141c0f9883d0329141e1bc802711b2) (ReplayFast.packedGroup 6 0x94080c051004e046c045869308f602341c0839300de15141a2834307ae04041f6849119ea341c5c28d9a82030f641e983d7011a022c0eb84e300de0144013811b0cce22ac45288ad0b9a17cc00d861109fa1e4c453855104bd00960b283d1025e02340eb8051004e046c04585e107020e4c037854509ae199c1c88347068a00941a1801b0d46111c27e8d9902020f5c5968b2b18c21c1c32783ed1a46219c40988a7026204d4193416587ae0f0c1e8812f011a075c02880270236022c2f08381072601bc2a284d707120594349801b09fa096c2af8ad50e0e17c41fc83d90f7e1f443eb87cf036f154411b86b082cb0f8c046805107020e4c037854507220e241a1844708e233d41f28d22811b092402883450686075c013811b011602341f885e109ae09c438383ed0c9e1254351408d811a059403780270a6221ba0b2c08d00a2009c08d81d7011617840378347068a059418282ff0a6223346cc885482cb01bc046826503ae0144013811b0116178427184d700de199c1c9834507120d0c02b87070be214c445283fd07f2006c4588899069213f434983e10e3a23042af88cd09221cfc2bf875f0781023602880270236075c04585e109c6199c43b881f011a36841a38345060a0bfc0b288da811b014440f808b03ae066c46884fd0035022e0378051004e046c00d86a70d42096c23384c7011a14c40eb806f0a1613140db825d0116006c028802702361a9c350846704b6266476584508117075c0db825d00de142c262801b00a2009c08d86a708f60e041c985450f6a0d0c000802f06d209bc0458c1284df0e9c6cd8f6d06a9097600d8051004e046c35386a108ce096c23d8381072601bc2a287b5068633b45cf83ad133237b40458c06836f0d0c12e801a811b0144013811b0d42006c353846704b609ba037c34700de17141a2808d1b32075c2718051004e046c1a1801b04b60da4282850109f20114353846705120a340db828310390a3601386c285130144137408d83ae0144013811b011a1a82037c289031a0a2412a834700a2009c08d81d70036140435083450512171c6cc828d07260e042a584d709c2193c1a1864d0ebe1a9c233825b08f6129c1d289b3078201bc39e871b13220d22146c02700a20b0c424885d059e2092144c0250036096c0584261804e014413041879b562ac439d402780a2061c15185c5051a0a240138195056f08943da42a380a2061c14687b507220e041a283e102b6113214cc345068611b41f6428987220e04055844d0b910a0e420881284df22ac46a83ff0fa9099629887ce8493096c00d42419fd63b0a110c27b0035061e00d87b504921ed4012815b015d03361a38343095a370c413408d8a02006a028c22104ca0334028808d06f10146132822100361ed413d8051030e18b42c241878036088413280cd030e1ed413d80530b6e090479982830c3a09ba120c3470a02130a066c7b502b6006c012824104b60a242e980ad019a1874645428984ca006c12d8221080d090600d87b50686090413282210b0909be028858484cb0094132801b04b609bc05742838ba616dc383426582ba1ed2110c01b0686088431e827104ca374412d8ff3094a10fc1fd427b86860da212dc7b504930d0c120422180361ed41a18221048301441b442218baa17e4066885e83af26ec00d419d902a204c22c87fe80df01bc46a418785de1a941bc414f8a22113c28440cd868e0d1433e40c5868a3ff2037c535105d006e0378881018a218c3458379019a1a8c35285b7111e0c141be8347004e0d1400d802500ae249c30f85a30be217fc30e884d0cd2210c12d82b704f602942c240cd818a01bc44088630d160de41be839307020d1c013834500360094066888d0d4e015c0a785270a8a11142dc880f1b32168c142884d0be20ae41c287110e9e184c216832b0b6221f42188843015609ea0a7c0c500de2204431868b06f20334353888d068e0d140a784450b72130c4078d9909c613dc142884d110e0e140cd8ff90e25053e06680c500de2204431868b06f21a9c4468347004e0d141a188830a6216b40a7880f050a061c4438d49106e0c0430b884d1b3216f40c941879106203c278849b03361ba20a7c0cd111a14c4062806f1102218c34583790d4e1ed4110888709ca087441b83290aa61d843b6857c819b015c062886300de220434583790d1a222c1be8347068a14dc30f85c309fe210c0668f490f1236b43ba40c5818a1ed410f8225106e20ac17081d710990316446814f018a1a5403788810f6a058447f40cd99de2132062c06f1102033443f87b507fa05843e24085819a248a037c06f010a222c124818705120a3c14188630f8a210c054804b10fa03141fb887e830f1ed42d4888b111e19bc1bc81dd068e0d1419086a10b221dfc3c487611b5a0a641588187109a09042ff819d1086170c2d182770ee506760c3884d0bfe0ac44478393004e006c1c4802505920b1c13d882b08860b9c1cb8565106e220c227819d110d061e15982b51086061c4154299860a19bc191424980de021444581dd0b7e199c3478697111a218c2d282890b961e246d687b5044608744158837059e263a0eec3470686138c2748dc3110d0216042888f0d26053c341888c810b01bc14c8085111a1a646b3408580de088444385510c0e053c33584450d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x8f60088f5a847700446a5423980220e6a014c0110051016e7e1836700b5089631c80d5874e03540f48a0f1bd22c841e8847b12490356385873d1b3611ec06a422183d63b8c7a342098e4e1c6c17241dd83ee12f41e68aa51a7502a60e381f7097a2a5474180a91d3906f60e381f7097a3dfc11681bd1ac5075e1eb834883832784246873b1b3506de0e08e9c834f104450c41a39ab2067639d8ec2833724f439d418d8a3a0a5a0b2c13300ad03ce76080f2801f003c380414f8bae292209ac449135e39f42658e5c82630d3441887190362046c4f0855d052608aa08dc0351ab21c947e68e2b102d0406328876481ff100c35c8fd081d30f1414b40db882a3e22066c10b1cc503164b2808b1f85020601983ad0e761cfc6ac86bd01060204505833b1d2902a606d804a811b08ec11e86a88117068c27d8d92810b18b41ce80d503d240c459083950fe101ce09983b7020e356a037c5c51c7d014e2b8803080a300440d381ad0051009e4c98d771f8d00967e38d93132500861a0840b1cfd006e2758450802300441a18369011e1ed2008c01110fa0084008887d1362006c039866707260e2434e86930d32218c447888d060a00943b5880f004e221c2af855109d63e6c3cf8051054d009e27b84d8804b006c0398699111a1a4c44785f30d3a218c182839307020e242a288830a62009466d8027041220dc2b2855519c1009e447801b07260e24443855f0aa23382012c4e309ca136444340218a0e222a008c0110b8a16ec01240118042014c006801b00e60e4c1a283430e0e01bc32783ed10fe00447748027196e0f9466a401180420d1c1a2806f1b32213400d807300a60034383861d111a199c1c8838100221a54349886311da210c2d8827e80df014c006870700de1364271808509ee0042042c021003601cc30e888d0be2014c21386671106009c2d686110f261c3424f406f8042223c029801b00e60e4c1c488870abe15440378ee9004e3382037c551003601cc0108053001a1c1c30e888d0022111440784eb19ba014425e8ce080a3006c3da8535105608940f9818d10c631ec16588428023014c010800d0e0e0144008405380360e4c1c485d70baa2834443888f0aa22bba008c88b084e006c03986670be2187444685a50c221e4c3c18011101e07742e58f49051e210c05487c480a300840068051087e18f4042888080a3222c1a385271b02138c2e28021003601cc333888d00a214d4219882b0fce063442182d70f41014600d807307220e041a38345111a1a7c4768d99057d0096010801b004a01440668adf004d014601280210a12175c013c01b00e6220c298888d0b8218740068706804b008400d807307263ba41a28343196e222c44184ef19b6053c12b83ed1fee3352010c01b00e6199c1a280ff018a0f842e485bb111a222c441884309de1e8416582d510c60adc415401b80421ed4110805300350086124802700a2046c01286a3011a075c04585e107020e4c037854509ae0d141a18ad50e0e193c1f6802107e9015e23f8ab680430d1c02880270236075c04585e1068a00943518d99011a0e041c9806f0a8a135c1c8802107120f844768ac304c226ca012c1d700a2009c08d808b0bc20d14012849707c100961248051004e046c045869300ae075c1c9806f071200943e287d50fae1f3c3e384fd0be616bc1e9855f036e1f42012c051004e046c045869308f6009404681d709c60e041c9806f0a8a199c1c4834301d2227c43288a10be60c1400d84fd0abe226c2a8857f156e3402074c3f90201015e01283430ffe015c234881301d2204400d825b07f21efa074c051004e046c04580570d26208440f806f103216b4405808d049203a43df87db050e0b442d3405780a2207c03788190b5a00943ff8027101602340eb811b011617841c083930a8a199c1c88347068a006c35184fd1b320a6440d88091026173c24d82390bea0ae44d9858b0f261ccc1e188110e2e0f82012c08d03ae0144013811b011617841c0839300de151426b8391068e0d140108389068604bc01281310d46366409a83ed02ca015c40f8809033a204415c8b3907c22b0c4d9416582ca04c4013886b04920ff43e04057850a059405e8135068e0144013811b03ae022c2f0834502621a8c6cc801b09fa023426b866700ae1c1c2f8819b0472097415c825f070a16b4809425f860601bc02880270236199c19388c084bb0c0c02880270236199c19388d083370c0c05e8381072601bc0288545004e046c333885110ae116459b832682cb075c02880270236022c1a28343026a0fb41a385e102621a8c6cc806f10ce22ac40988a5109e0c0c1428616826b009c028811b02621a8c09781d70116178426b8391068a0e241a184710c9e0fc413887068263009404681d700a2009c08d808b0bc2138c1c0839300de151426b8667068a0d0c349801b09fa09ec56a80450e0e04d42f8830b02620fb422984910c960f843ce881110ca226c3758285125d04c602880270236022c34981d702ca006c27e827b008a04d418584e30cce219c4098131114d059602880270236022c3498391071204bc1f1847908f602340eb8381072601bc2a28343003609ec27e80450abe04d422f8cfb1a62343c2aa87431b3504d60eb84e300a2009c08d866710f2208446983030263066c2a6402582ca) (q (ReplayFast.packedGroup 6 0x2f520bccae3067a0df406d875d1e7e04fc2f28d3d167613446a84137879e03a2098c137071103a602b800d01e2200c07486e502f2071c0ce8131077e10542498e0b065106760478393092e3a9c5378e71041e355c74e87791d62044c6fa4179900603c407486e500ae2d741c9828c826f3d3407f8fb30e7635643928f5308ba3f6a07fc45708aa0e42074c6e500ae200c07f808f038e03a4153805701fe023c0e386e501d2149c761873b1ab21c946af8f531fb6081418380bd0d5e19042bc8057074e0d04114860f0aee1c0447a81b5026e1b8c37341318af230a2074c0f1074e3a9c1028d5f0da23564394873b1fb60f041f1847b01d2046e4018ec3183103fe02b80f110062d6c1928ec30e760e5c146405781e2200c1d3811b00ae03fc09886e5184a0efc20a849307261e641a84131805a14740fb839d04863bd47eb82ef094e188409840ff80ae046c078854f1006067453a8a79183a03fc6d58d9b184a12340bc8c32833b015c08d802d01e2200c1d3851d033a0c8c1df82d913c2273c35c873b12c6100c6cd41c18cae36c20cec1f701e2147402b811b005a00dc4018b3d069a129c76c854713c21bec35c873b14163acc6d58d9b0362306c2438c21067a1a3480a822a80af200c02b819d14f62d8437283291849067602b80f1069e200c28e839d0e563bd40e18367033a092c0e3875a833b200c0788057073a3bd40e181f7048615ec5b24057801a03c4401805714f62d8460e808f0dca30940bc8c33091a2adc6cd812f0e7a1cec3a387251fb60f8c37980df0546384c0b4840f04dd05e607883970339015e07888030a3a05945ad805703822d720b2c1f70a3a092c04781c70b12164c5068f73154218fc0ef405781e214744018b5b00ae05946d5812f16a21cec4f0838b1d5d046e401811b17f203c4401851d03ee0e74121872b17fa15ec5fb411b81e2200c1d3834104fe046c60e86e51d86309439e873b077e214c5ec8f6b0a26278208dc0f110060e9c28e81f717e6046c5fa83c3077e1234173411b9006296428e8037074e0d041c4847f081636ac39d8d59023627847a98c8906fe0e2c0ef8ed9025e2f340bc85f9048a040c07d427f81e2200c5fc8a5904962d5207fc3a71a8203fa137c103023e10e430689b284cb11fc4df40ff805a00d41d383410e7a1cfc38d827f04ca1af44e7834d04de01241ed83d50d6103c6401828f01e200dc1a18b6317f63e2c0168d9b05d61c6c07f89ce8687200c3728c2715060ca2078c0f110060a3c61883a70682307c24483c10e7a1cec6ac83431ea5072e20781ca868704bc28b8f4d1ed610247578bda851f03c4147856d10062fe453d86e5184a0fc41948b60851f03c42b68803051d0afe2bb8b6081e3200c1d380f114fa2a0415f84e3097a0d0c60f81f70da624545b18c3517f600b41a2c08113990d0e0788803057e0fd45b18f8517f50afe01b88031506149c00183a7185a0d0c1ce81f717f609ec5b18d41079e00b42bd8d9b184e0d6461a847b082a3d4c31686d5068a1d5c09788b7057e11c425c806e8687200c6168a830a4e000c1d38c1f03ee2fec13d8b631a823eea13dc34f011e071c5938de081e3149c00183a707b212f4078839d04f607dc1e681c9122a18cc5528b31068e3fa438c8f47139e1b441e887291f6210aa13dc4bd100607dc3698915097503c61ec84bd068607dc76c8dfd04f60fec4b18fe90e321cec07889ce87f7200c1d3834117e63d1c28c86cf0da235641618f6b0e521cec5fa8bcd1f5a3ecc09e8ffa8687200c1fa8b5b10060e9c1a08f470a321b3c1618f6b06862d721fac08f03790f6640183d90ae22fdc1f8c27b005a3e2c4b182eb1f66100c7b243d990060d3c2b881c316be07dc04781c705fd0996016871b04fe273c13284290e050afe29082be87a7147c7be43c580a2160a13fc40d04fd0f0e5fa818d17f90e8e2b88b62873715ec6194397892a0d221c9c75d01b604bc1f18391951e3d4a194c08f06510e261d386cf0e4e1cf458d4385892e19121c0c26919c10dee4ac8b3d094e0b921bcc51d048621cc1144305873a2ddc1828b9286ab100c4b14351961230ca1a4c3bf0c310d1e4018942838306341df81c116c90c964018324868b10543ab8ee907a20e34471834a8687214c5a8433b8af22ff2127c24f1cd90cae207843686530484135895a864f00bc7c043258dca2d72191cfab18310c767d58c1e8617147458543099d6a2c2a182c6391f2d0c0e3728b8c85930dec164430180f23a3c4d9419b833636aa17fce391bc10bbe28e82d91da90b9e27683c085c740447ae41d78956075a080c3bf020103fe51e80fe85af0e0c1bf865b028211e2168cfd90ddd0b2624483d70a590b0e55f8daa85330efc14c42bf883e08e215ccc4f10a6335a08bc5d5012e0e8c6778d9919420f2c08b42a397b20a8c61242b7863a3d8a151c421077e11e41518800854f15e461042a3822e33ba14cc41f0a4a08e2147c24118390a362bc8b6485133f845ed42878542078a142c57317290a0e2e785d106a1032e3288297072a032c23a83e3025e3eb43ca8f5284ff146c381427b9fd21ae2138c3bf141a35ac11c4265869a0d2c2d983d5093909860fd86231f2d0046008853a84bf00442ab40c78022031a067c011019d02fe00880be84bb0044520425b80223caa124c0111f25) (ReplayFast.packedGroup 6 0x32f2091c0d50006185460640fb8826322206ac00301aa059406280370a3a000c07d8b890056048c7018e950362034c2ef83a5021613ac378412380061aec35c8e4f031a05c462340fb8a3a000c091802f000607ec08f817d01f6041c0498b6a81f7047c01780fa831b35644f08f53071620b207dc1fb00da03ec38c417d805e04de1318fa882470e940858fa913ee1b0425389e106fe3bd206ac00301aa185460840d58006059430a8bf10006048c1d28037076614745ac80d5181e04c45e8810901e70a8409980f2826307dc01b8097021a03ec51b40d5805a00dc1df89e101a9048e28e8003024607ec08f8b59005a01b438c8d5913c203ec7a983bf17a204cc60740d58d721c641ab40c58062330205cc4a30189024e49a86bf0e4601b2035c4991225016e3478f9480af25142778948806b00b42b3834c800b09cc6c983768007000c02b817d0009000e02b8005148e016c02b8005100600d43be8e0d000607a40358cdb128e0724081802b066608ac1028df701a61b72035c05b000a00d400180571c1a01ac401857b19c6251c3188790806b05f402b400380d60e74001805b00ae001440183a70efa383408181e9006a0f0423d828101aa024c05c81310e5626bc0e4839d0e5612f40818b3110b504c666f857319b902e6081839d0a3a3b4c7eb872b098212e43108adf11e63974499409380ae15ec597403580ae38343be802b006a0e9c1a0873d0e761cfc6ac8725011a1af46af8f5305063eb47018047033202e4183828b03b2075438186a9078e03ac04940d5800a015c70681e90efa040c03583a7073a18e406a86bd0e7e0f0423d8a2a81ab001402b8e0d03d21df4081893480b70634002c05b00ae03540028b91048a035402d8005172215e45ca806b074e0d041c981311719001606a806b00b6015c1ce813716ee08245c98571171e1cac289820b03d60012104c1f7073a1474121872b172a15ec5c7413783ee0ac4522896b0609035602b826900ae0b4c081806b00b6089406a839d0c5a00c42b881371706041447d8172826f015c01881f7005e016c77a82ef094e15ec09b8bc0811315c42bd8bca80d7015c0358089031a082445f8ccc84130224035818d15ae2b4c02b82091996284c0f581db18e508260358089031a015c77881eb18e615ec20c8cd0831b015c1d38031031a398441886b909ca17aa0c6c057003613c41044089831a07cc02b806b0112040c1d3828e831b015c03580891f0a0882035c05b00ae01ac5c5802f04d200c40fb8571176e1474131857b1f9e2ee40f5829716f60dec5d8406b80b609bc0c68b9100b609bc02b806b048b0db45c9406b80b609bc02b8245074e07bc28b806b05861b04727827b1719063602d826f00ae09140c68b930ae225545c78e4f13ba01aa0c6c05b04de0e9c28e82e7078236ac2468b8d031a2e52173c05b04de015c122873d0e76393c6ac89e100d6357c1df81d9112e2e32122c10716d2214c18140fb8e4a11442628d591ea604bc6af82050a3a27842b0838b1db2077c2ea85f9048a03ea147c845126907c631a80b48113201c02b405b80ae016c005808f01be1bcc00b81dd03e20a3c08180890ef21b941738af706523362173c57900b5022602b805b00161bcc06f801703ba07c4147822102063c5c0e3808f1cce00e401d816b089602241f08e89020a0f2c5758c4883e305ac0f481f1153a2c9a147c28f0de605ac02b805b001601ac36085791ab2357c1028b1d1d5a2bdc709408981be1bcc00b81dd00ae016c00583a718e61b9429780888547125c0bc400580ae0e9c2548d5f000a3af208cc1f3023109060f98c7c84431b940ce41dd84aa047c056405b83ba016c02b826915ce1b941948cd483bb016c02b8269199a09040ee405b80b60d3c3698b1480b707742a783f503ee077402b82a300b608842b882d99996042c63b422183ba015c2b8822118ed016e0e3834f011e016a151c05300ad09be193805683bb000c02b81dd04d209bc1c08103038e000c573808f0de639c400b803b00723a22137c00303ba015c137838084ff037c09086f31ce23a7400b80e284f71cf4560834884df015c00181dd04d2071c4018ae7011e39c43798aa1007600e470989b3128e1bbc118806b189a081481386c083bb071c1a7826f04f609fc08181c700ae0a3c0ed81dd18810a3e0e3834f00bd09ee0fb805704fe0a3c369827a851f09fc02b82d3199e0a3c0ed8c7b038707ac0e1428f84fe015c0fb827b85a62bbc13d427f838e0d3c0b2826f8da6017e04780df00bd070e18f806a836b0f74224419d8216041c044c08900d104de59e82e4823715b45fd40f187be3cd2074c1f30256237412a8637066d032e2bb8bf880af200c1d380f100ae03a4065811b078215e423d813707260d2435c8719036a2ff209bc13701d2200c0ce871b05d600b45fa419d826e200c07483a702360f040ce86b917ea06d61aa89ce833b03a41d3811b078204dc40180350e4a3cf44e78bf48237032c09b80e901e2200c39d8d590e4a3d4c7ed812f07c639a47c58bf4819704dc074805701e2200c1d3819d0782046c2bc847b01963b0c61040cb877e032a0cec13700ae03c440183a706821cf439d8d591ea604bc0ce8397054e1cec0788341074e015c28b83970e7a200c7b5857910a62f720cecc190a2e3d347b584091d5e))) (q (q (ReplayFast.packedGroup 6 0x60c14d80d10c3617e409781491166305c6858c5d04ca2eba00cc0b1001a063c0e0822d00320ce40a3818481ab280408e40c583b2003404a815b028a055c0e080b1038a04543c680d0814b07dc1de851d141a05940ec810d0206003404a803f0a8e3e8c0cb81b103760454122878f12e60f442e0818301a205140a48147028608bc1b182050ab21a940528bf1171232fc01582e6814b0e941928dd5181a0354607405782fe015c035c0c5182100fe1de851d141a00340fb816500d6130401f8159014202ac0c580a504a20c143c6829d84b60dc42f688890f86101443d4159807e01ac26083bd0a3a283400681f700ee0564133821104420ddc1828f6302ae05740c086530cb217a47688db7013222dc058802900de0d6c4964159807e01ac0b283bd0a3a283400681f700ee025415b833902b21e3414e42b783ee00341de851d141a00fc04a806b0982059403b81c1038a06ec3c6878f053b02c449f829b80de0bda0e0c00d077a08cc115818f028a055c00c8aa303060a740c2cd3d01a30f24068418395b60bda076c3e71da100fe03583bd0a3a283400681f7053606140c58251060a1e3404a8029116e00fc0768f6306160702076c00d077a083c69e813f068500fe035829b030a07dc00683bd0a3a28340c58305012a09443c68029116e00fc19e80d91b6224fc057403f80d60a6c0c281f7001a0ef428e8a0d03160c1404a82510f1a00a445b860702ca00fc119822b041e34f43c7834315260b8c15b815306c60f4449b88690ab21a9402787d901da060a14dc165077a147450681f705360764108865b1ec50a6e0b283bd0a3a283400681f703b208441108f63065a194c6778659057a3b446db80690452026424380ad06e2058c4fe41d9801a02540568371023b0a6c3c7406b807e0ef428e8a0d001a07dc77a8547070e36440358e83023a025437e81d904f904761088141023909160dd811503b31e3c12241d18ca212543524195827e3a22035c1f70a8e0ef4190806b0422088419b8f6302ae065472b865303b101ae19081f71d063bd41c3854702ca00fc1de851d141a003403b80950f1a1bf411e827d0f1e074406883e906e20d3c72b825902fe224c2d18fc70bf2186c027848b00d6056c0ae846e869f17041e441d1877a1474506878f0f1a040c0b281f7025e05140a4814702860adc119822f06c606c40bf85591cae0f4449b86a5069e0c940e88487091a30646ea8cc883a307441a8847f18ca2f14610435198ce30a41328d24864307dc2a383bd035e0cdc19041fd82122f72076c3a9025e05440fe81a1069e03b41e0848718ca0414610434f88de08a219bc2111ec6194c6d74321877a07dc7418ef5070e059428e8a0d001a02541a386fd066d015e1908056869325d43378978864313d4278897a835f3d641904095802e008c04a8115031e094413e8d3d035d0d1e37e834384fa1e34549835f15ba0dc2190c0ad1f46065c05981c71b1e0bde1b8835e807f214c01f42f1864226a417b89c70576275216ac09705de24cc49f80b2807f059401f42cf93d6166c178867b13d90b2e0c58546858f07143c6823a827704ec16589d3058e279a165c2d5059e271209dc9a113720b2c4d6403f877a1474506800d03ee01dc04b810d007e35cc108813b0982045c7b1430584220c12190c321138626a219bc371056d0c9e1b88322864b240c47c82d50576247c3b98906864723dc48082d50576246c3b98904807f025c00681f705de02cc05683711b1e0d7c00c803f022a063a182cf63062208aa076c73b1ab203b215bc3bd0a3a28341828211056d0c1659d83038f1a3892177c09700c609641288c9915d63c7c3c6825b0a8d0bae4c4898d058e262a173c033076e282c366808285cb0f440fec1fd1b550b4e6779003055109ee0a0865b08e500d60198e35006a04bc13d42c399323c72158c4d50abd0a660168358801303dc0048086852f2da44af8b76851f168c1f3828386e2389213dc4a71bfa3aba138c033169613c4728426f90a605ca132c107081e1b6a131c13308fe3dba122c13f144900761de851d141a013409f83eb09aa15645128479003a0e0c6318635024508966c9856084130ccc0fb878b0c5e062c0ef820884430844196822e8413080428e878b0c5e1d9417e82f50c9a2d220dbc12101be106c04b8fd915d6038c0db41fd8e7a1d1c132418d97da386a0bec02f012103ee06f899b021a108c09d85a0812703ec0fe89e31d76024a07dc003031a298c0fb800d069e1474104809318220d9c1ce887304863bd47eb8c170972130431085dd1cba05f412480fb17a2044c4994209800606345f88a6303ee147425e872b1db20e744f08c0d0e323aa41258b58831b14740c68873012607240fb8971152a0ba411584bd1db21e2c64590150df506360c6851d00060e940fb834f0412024c1b3839d049207ac414418d80060e941048093073a3bd47eb84a7031a106c08988e6831b000c0c682e513ee1c64082872514623152104c1f7069e147425e872b12e2072476c839d02ca0da437d86790a2107662fc8ec681f7000c07d8c0e83ab04245e8418d800632fc62380fb806e03ea0bec7cd111104c60838b7e82470a6413840d58902305a049c00301aa05945d28123005634140fb8cbd09ce040c0988c53020a024c1d24131800603540b28ba50262) (ReplayFast.packedGroup 6 0x71c115820f06ce071c03a8116800b03040dd80110116149c04984d3003a367c30a80dd06d614740b0827504ee00141088043071e158411d85f901323b420b0c01101163e540b041d5843a05fa0b0c561043a056648c84e9122d030604980110c2a0dac0ac40af82920bac27589d70576272200ec0110a3a03041df801d0ca21d94100406f97c230e40838c80803b3f5c100801103aa17541258fd70402004406083bf003a079c0ea86570baa150425c83a107060dbc0498117041e03bc116815b02a20584238806f019202ba0f3c51d03ee086c0dd8c3b0a8d007606083bf0022147400e86510d461a843b286650abe124444984dd0b1a167449d89391fc5062628e80610742048a0acc1f70456083c08bcd75018f009406e401d803a03041df851d141a092a00ec01106de080406083bf0a3a28340fe8011097213040c4818103ce062c0458765000a3e5c2b18657070e045410e80c7003a045c0ac401d99de0bc400e822883fb07f4100c1f70a8d07f60fb8d751f2e0e84008809301ba08ac107802483b309cc188830f044903060fb80c0831b300c5ff8c0103362f3a060c51d03be283412580c082b30abc52140c1802206342a38f9703aa030467780930742037419e836b094e090c0d780a51126055a060c093002214740c68f970742037419e836b03be151c0ea800504120564060820f11260092056cfdf0159075628e837f0ec9034624c80d08383296c5648aff160201dc581415d82ba24b20d7c2f505e202920c6c51d03ee077c506824b031906ae67b8c0b197601dc67f418d83ee077c008851d0a8e1d9400286610b323f5c1ce836b093235d449f848b07da27c44fd83f713e905fe19180a482af0bc40c58993045606ac01240dd980a00c465a40a5874a2f84640806918de01de0178abc8023004406e8077047e2a5203bc3bd099e12cc2fc851d06ee283425e8077014a01343288d3f0a16322c2db8f2911c2168a052c3bd0a3a133c1bb84b3141a12f46da80771f2a016c3ee8691202a02940e68d3f07d21d6206ec3cd002101c603886ad0df900560ad8167089900461de8011007a03541254011877a004406e825d002a03541ce80771dea3f5c00684c10c420a3a06ec0dd0022051e1ce8ef481bb051c0fb801104860374008839d077a147419683391fae00343c686211f2a0dc476886651c4a0fa413e40dd83ee0374260801112da01dc1de815704ea09dc1368e5d157200541b88e2507de16641568061073a090c26082670bd20c147eb818b02fe110c15e83a506f215ec20b417f86e221a41bc884b10520ad44304157802225b406e814706e2090c6ba839d00ee0ef428e8fd7001a05143108e4d1f2a3b4400a8e2507d20454425888910c2203446b84f50625051e1de851d14190376592801182ca0042025c0dd00963da46ab401d803a1a043438928803b243433d890e8033369c6bd81968023004400c8077077a14740068a0d003a098477a8ed109820f9c091801505ed0076008800d077a14745068019040201dc00e854712c218d431185a307ce0b5c1b88302803b0e1c0088147003214f40068201077a0dc400e8f6301de062c0ac401d86660ef428e8a0d040208440ab815d02c60bf400e824d1a79055e1198331030205fa0a3c01900220ef428e8a0d001a01dc0a382611dea3b4426083e7024600541414147803200440068383077a1474506820100ee051c2a389610c6a188c2d183e700e211c413d8e8c828f14f43c84011828e006410081570fe601dc1de851d04c23bd47eb800d141a0a4c26082ed05d2168c2b2821f0021051e00c820102ae1fcc24c8077077a1474506800d02ae3bd426081471fae006413082010fe6063408181af0aca0844157855a835f08047ca86ff1b920c120c6c3bd0a3a283400681571dea00641308ed104021fcc04c81dd023e28042458968830b369c6ef81968307224c350415986660bd418b860302b105fe1de82111a7a1e34067835e82fb1a1433a892a82b30ccc0c641578032047c0ab801904aa08041de853d035d055e1de851d141a0064100825505fa0bec18681d88033185400c41499356267c15989a6814302847764011813202cc1b883cb0f6600420a3c0630585031606286870cee24aa068c48b01a1051667790031b15050e0a18a110d0e279a0a1c6810cfe19ec4f2411d8146253a068c11d01a1008e0118de48277018c04b86fd0ddd04764bb8671142219b44f240d58bb237aa068c13b04510316486866f122102ae62e8cc702fa305a052c6a70c9a3baa04ac0a50749015e1148029805207f46104029821604146324019877a07dc00c8029060a0cdc165403f86e2264a014c01902ca00fc1de851d141a00340fb809501aa0964128878d005202ac14e800d077a147450682510f1a07dc77a8387047a05fc1b888931f8e01aa014c00d077a1474506801904a21e3406a81f7012a059401f83a500ee0bbc0578d8b03060294014825b053622dc3f0861b0bf21fec71d4029801a0ef428e8a0d04a21e340fb80951dea0e1c02b8028814b2c440ea8c0c803300fc1d283bd03ee00641088221065a3d8c3298cef0cb2196c15e815702ba02946db848b027502962a384af12e500660b281f7007e0ef428e8a0d001a01dc04a81d9021a029426080c501aa02c400c81b1038a0454163878d116e)) (q (ReplayFast.packedGroup 6 0xfe24c846e802b15ec2b98c2d00623372008c3cd007e3a3c0028075007e0e740fb854718c6130400a874100220d9c36f809281430d945d7409382b20152008c03f073a07dc03a8c63002a151c25c81df065a0ce445b800500220dc4025c32d007a3a4c06a804a802326143c6801106c2136c1164075807e0e743c8800503ee3bdc2a3859f0a96130403a836b012608a42f380a102ae013a050c52105520c547f08604812700641674075807e0e740fb854b0a8e00142cf8c6303be3bdc3c88019059e08a41b880750456009c027407585be062c1ae8a0905e228ec089860480a30874013403f80ea014400280750cc600fc3c881f70a8e130436f87410116024a04fc1c70137012c74e409383ee151c25380930452026c6788d19182e331c685802f021604da04dc0030355024e24c806e8117089c047836b1326015203ac61503ee00fc3c885471dee0dac00c80050dbe129c02a89930316034476f81af05e2000c1d2405581ba000c035403f8c2a07dc01f803d000a077c2a384c1011e255c39a82df0316015403a403f83ee077c01f8371130900fe2a384b903be00fc002808b116e0cb4008408b8a8e12e40ef8005007e0ce4196878d06e20d841af84db0d5a08b41968339116e077c0a8815b068d00fe002803f0ba617541678b23168e15c45a7403f83ee00fa03ac3630d5a0f24058403f8a8e130425c81df0f22001445b8ef7007e06c46ef818b002201d41678edf05e2052c24c814280eb151c2538c63000a08a417882cd062a3abc03a805713ee20c45b240758156082c68f405799b233440cd8c50807f3bdc2a384c109720014115831b09b6015c13385e9059e00fc0274057800a151c25c822b09b60c6c45b84c118c61e4403a82cf011612e416a80570fee013a045c0a10dfa084a03acb0f0bd100460c081c51a8a04540678758800b001428e8011073a1caa037c17d124219bc48e405f8c0a0512013c4e3004d00666ba8018809b0eec026404389720f4a00ec48906e5004600e8005097a149c049801109a607dc1e68a9503923b646fe8afd05d20cdc598814d1956017c31f80430f1e04fc2fc847908ea0d3c0af8f8280bf001425e81c9166207dc1e68ed90a4e024c00884d30d221a6c7b18511043e02a41b44043800a00741e68a9505d20594021405b97c200c4637401d803a07dc77b40259916359c0e68196803b001425e89e309c6149c049801109a614740fb872b079a2a540e48ed91bfa0e741158b31060a083c1b488f119160a54317827d0ee6026c00e813f0c55007602f801d00b632bc1d68024808700140e481f7097a3b6418283cd0ee6024c00884e313c61474395839d00be2a946fe84cd00860076037810b0039017e65880311801010e02f8bff19d233c465780430749017e1d6802500b700c40c6404383d62a62012cc4518de2e1c659803301e500760848bce800b1854002833d000a14740fb80251db23bd41c3852701260044269801d0c4e010c18586510abe128c805836b01ba017c10e893901cd010e00281f7004a3b6429380930022134c00e862f0c5a181c02d81c72016128c2598679132a010c641405b800a14740fb80251db2283429380930022134c00e8ef5070e0dac06e805f00ea069407384a3043a1594329805b022a02fc067892c80eb147429380930022134c00e80050c5e186c16981f70c5a1a643468f63043a23dc482890b12260ad403483a508fe320202fcaa51c720f144a94025800a004428e810103ee3bdc012404399d633e465a8c0519e6102c017847f02161d32012c52701260044269801d094e07dc002862f0c5a0dac01281810316022c57c87730086017c1c781c1014a05fc08a82bd017e033c0ae405f8a4e024c00884d3003a0014317802501162be40c5836b094e07dc316851d03aa158a021c005002200940458af903160dac293809309a6007425381f70c5e18b434681d50ac10096049801101ba0dac25381f70a4e134c00e80050c5e18b4115875b0422083c05280430ee6364c44980ae800b001401280519afe056c78d40258a4e024c00884d3003a01d41ce80050556009477a852701260044269801d06ce027c06e402580ea0e7477a852701260044269801d00ea188400282930a3a1d941c782ab014e017c29384d306d603743ad802513263b4404c805080eb059403a852701260044269801d000a0aac1b580dd013e3f1c11380e6813f147425c84c10a7a048c44484f509d22034045888480eb05940fb80050a4e024c00884d3003a14741b580dd013e3b6403a8a2104362d0a04fc0050a4e024c00884d3003a07647ca809f014f022c10d8560813f004428e85270126134c00e800503b23e543b2838f098203741b581f7055600944c9833304f205ec0d6820f078a18fc0c780ef013e166408e4005814e001410140a7800a051c0028093002207dc05381c72016065c2518da7132a0372053c01106d607dc00285270126134c00e80dd00ea367c0d28dc30b1a165c05c863e80eb065c6d38fc6803f27ec4ec8673014d001629380930022134c00e851d0972130429e80050246062400f8d9f0116071c1b588890d6e037200fc52701260044269801d0a7e147429e84b909820014091801f031e369c1df8a0d0312010e00880930456092c107836b018d001629380930022134c00e853f000a) (ReplayFast.packedGroup 6 0x12dc31b41378ada012e5708ae5189a26cc106804a8143333c0508571199502860968ccf026e138c5698ad7027e08343be885303b6028209fc3ad199200d405f8cd0826f333c1b68ccc825b2fcc5fd89410ada2fe42b98bfd0c5a0f32091c003180d04762418c2281fb04f475140b7890602da05fc02b134a120c05f40b78056379c1e081e90e761cfc6ac86bd00fa02dc07e40bf9bce07a439f86bd0e763564015807d017e282a08bc1170ae221b208bc035185d045636286bd0d823564019897d1d29040676f85f70c5e0be207ec03312fa1aaa079c483184903be2418d1281cf000c5d040d98aee2d7a068c1fb0c5e060c17e40cf8a2e07bc73984a90d8208146ac8f270611032e61481ff17b9031e102812f061103160f986dc815700145c88577171d001e401800680eb34f412985a2801f07b40074007815601d45aa8033000e2fec10581a31f99001e1d68bdf14a6295c0028bf9128e15dc00785171d862f3439e808110a6001c7df8bf480eb01d45bb810b038501d603a81a31bb901d60158075018a001454a83cd18f6091c303810b0e122a9c15c40c5928e0c7c7064075818e001400180cb00ea031465a40cb884e0b640858752818f000c65c8c7b021601d2062c577196d03062b68cb6817315c42b68cda80eb1df43608d59005602e466e8c77000a0eb4019807d1faa336c6ad82050af201d4097804f0612334a05cc77d1c9e1cf43608d590af636ac05c800503ee339403e8f2f017f0cf472440b9884e02bc1de857719aa338c03e84950ca2143c19e82051c4217ec2b240ab801a02aa059c57717ed02ae0f9842701561e4419986070b0e17fc05c9007017e2fdc05980050ae22fea059c0cb17ed02ae0f984270f220ccc30385870bfe02e480380bf01562e3c2bb8b91000a10641428b92815702cc1d580ab1f7502fe0f980be81571cf439d8e4f1ab21edc05540b98006109c4298ca101720b9465940b38f2207cc19985870bfe109c80380b3017f07240ed8afd166a18ea05cc0631942025c75c82a50dfa16543c740b383e60ccc2c3829f0f22181c08f80b3000a09040d880b91896336c1d681070f6e145c74d86c081733cbc0838577189902ce0158c4f081e041c38240b186da2e42057c46519c102ae6ee8b688153000c6004009882204cc00440a78aee32d2028c0df00a2005c73b40a587ae0caa02ac60f0682103c7b586d90e4e1d1402a4085892e0212050c0a118e6041462440a18216272a04fc6d704163c6204cceb30a7101d6205847f00e900060008c8880d70ebc3974021892e39e40358734802700dc010852b006e0ebc5188021191e004a049c00317dd022e102894c80ef2bac168407582163c3c066406f881611f4307843480d700ec01c832e80bb148c148405781be017202ac1cb1e7a10ea028c0df03b9012e082877c806b199c01a403f825e04cc1444035801a0042014c1ff025a118a013ccd7172607fc62740118c2a0042012c121094202641ee80d9016500460fb8027097a072454a8b310022292c012812101b21282012c1f7097a0e746fe8f7f024212841ee816308910046008802703ee072425e8dfd152a00141fa84e3006a08ac0128205007e3bec1148543005202ac0258c2118522d941318bdc809700c402b403f83b6009a01ac1c915fa0ccc196858f032203640bd8213045a056c1f08efc804b009c0fb84bd000a00446dd8025007d009e0fb8011000a00d41ce863300a2009c0c28ed90a92147c02a804b009e02a41138d4506e2056202ac1f7073a152428f8ed90c6606140028ef7009e01546a280a0804f004401a80510c6618840fb800500d60aac045804f06e2009c11382df02b1009e25c839d03ee009c321875b01de056c72e81b51da101ae008803500ee18e402881f7000a3bdc03a8093009e01ac0c58371045205242b881eb186901ae0fb8ef7000a08ac1b8802680a300440fb800500a20aac04f8ed9009601bc052822700d60dc407340a5855602a4035409f80220144155832d006a18cc31c862103ee00146dd808b00de0e9404f822703160c9a04fc06b06e20e9425c80050c861d6c0b3815b0ade029c72e8933182a041462d408b865a023c0e3809f156608b2028c011006a0e740fb80051b763bdc03a80c500a2152428f806f0116351403580a186e20692045c0a500d5015677b80a503220dc46b4805480a300140fb80751dee18e46dd807700de0e94028822b03160af4221846e80a3001403a837100a201aa03bc6390c4236443b98113083609dc499406f800a005201ac0a100de07dc008800500ee022c76c804b006a024a025c08f038e012c17f403583ee001401a40a986322652045c1f7000a36dc2c9809f0116024a04fc32d0672023c04f407783ee01da050c06f03ee0ccc03bcef7000a024c01ac04f0ae230d469a8d2d19ca2f2c03b802f0752098c278803518d9024e60b8d1f1a320284663408b894e013c2b88077986a34d4696807719c901be00280111b76024c054849903ee3b64155832d06720ccc002806f1166089c0a8815b032e2a946d881910b260d1c6c2808a8153004404982ab06660b840028dbb1b6e17f400a80a902be05540b380fd012a23a433788ea815301bc0a8815b01fa0254053c3490d0a19d44c040a58456136c4ca4093802200146dd81f7007e01d66cf81771b79)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc205808c80df102c23f860f067e0f5c0378f870a521d22046cb61067e261a042c97f16a50176003801f0082017403ecb5b00162ed202ec26916c22d441d6802680831854003801f00820014429805d16b62d8c03cc18716b9018601a8b6480bb0014018805d0ae22edc0858b8280bb3ea40298e4f176e40245df4041803e001c0028041009f2d440298b7280830014027805d16c600bc020405d80a602945ad404f8342041c0848b52809700c45af4041803a2eda013c3d70912103c19f860f02123e1c294843c803f009c0fa80271d76007a01fc50b0a22133c1b44015873e04946f98a3f0926105403083bf1c16097c00a8256804f007c003800d0082009c13483ad010a0042013c041003e001c006804b000a00fc0278005022e0e7424b862d163215c4013404f806a0174614804f025e04cc7f08bdc80bb048405b404b800e007c020804b00ba15dc0139005009d012e02083ad003e01e4025801f000e003402e803f011a133c1de807d009e08140978e09029e381c2b08399072a149437f8ea3014211ec7d9873b1ab215e406540a1824212c4224408d892e0cf41be8e55077a01f41028e091c0e1dec1cc8395024212c409a403f984e00fc02740798ada017661280f31ede04bc0998f088083007c0038041006209c427182690e2a001457481eb06e901060018041003e001c006805d014201e406080a100660eb46158c31053238cc097875d073501760018041003e001c00680ab00ba01e660480050245017620a84930776382c1d6807d009e0814097847108ea0f9c03c808d1c0e048402e408d875a30c461a842f1ea2273203cc493067a1d743278e55186237047868ee8809f0eb47b78def00f238ca020c0030ada001c005801f001a15dc0208c2d14e603741df8579009e194428780db0c5218741f385a31c5a0ac2020c007005a0eb42bb80330006007c249856d0016105419f800d0af202a41dd80411c16129c25b84bf069a20c40618719051635640468e331f9a04bc0cc847108ea06cc1f386e70b460d4c32b8a808153124c6048179181501060e48b310242010461a8ae3099e142c02680a39916008c0c940418242072459883bb075a124c20a833d0caa01f410280410f1e0b8c0b680ad01460652040c33303e61e442c386af0c4a401a00fc803000e007c0028269000e02a4589801f000a001c0168a6914ca30742bb80ef01023eca054c0a91626001a054c01f000a001c0548c1d075a15dc60d84cf00fa08146a882a6803f001c05580b1162600c4138826903d6325c0f4833309c60dc420c879104aa161c08f8d2d003218d405a865f0bba123c48c8163003d02c60558007005a0eb418e40ab800e02861d5820b00fb00cc0418f77006600b46fb808300f3100c74386ce802b0e7c03082490a460ef40928a3f092637cc148825f07ce036a003c015000e02ac0504007802a01f40038b8b001a0284002800300f22e1a050c015000e2e2c03e8b930ada3a3c5c8407d802a01f40018b8680fb00540068007171601f4055801516aa00340038b8b00fa00540068007171600145c88a2f0d6605d45b482f30d8215e45ca849702f203a414b8b8c80fb2e4c4b58b9316aa28bc058839d03ee1cac25e8a4b122a03c45ca841d00690056401801480f3133c1cf83bd00c238bc0948ebb00f2088c10c8e07029e15841ca8525096206a44d784f30d1e28a200ac007002a02840598003000a003403e8cb7017202fe2bb80dc81730eb40018ac7158a138c05c8115196502e60028cb7092605e4057c579197501f60038015014202cc002800d00fa2b9c05c80af19aa269439d8d5903fe05d462640af800a336c05789470af6338c318850e815f001470686c10af635640578ce2817300540028ae515c20eb4050800d09c602e4671849702f202fc66a40b9875a00ac1a2407d80fa02e40f78033075a00ac067802b0aee379c247804e80fb01f405cc1ef1c1a393c39e89a5075a38343608d591c6604bc727873d0af20f046998cd908f6034c19e8e3c80fb00ac74086b3099e105424983bd1c162b8c02683ad00fa38cc102812f1c0e0104734852507ce178a059c02b00660eb40028ccd03de15e46f38cd10906033c66440af875a01f40638e328143001c00a800517f22fcc059800317de29640508bf509063ecc39d8d5903fe05d45e640a1800a2fe4006849302f20cea025c0031806120c7d9873b1ab238cc0ff812f1fc22f3a013c11d17ae2f0c6114015800e028402580b9000632e4577801519ae269439d8d5902ea009a00ac0af082a124c070801519c902e60258007014204b400680b9026e3bbc3be810303ee050e1408010826f02e400180c1026d03860fb862d067a245435387850456130407085ec8183124c20a839d024210bc6f98621018104de2b880dc81830f740fb84150776382c7688a4a8097003400380a1025a012c11b83ad15da138c01580c119c20f343168081139a3392060c3ad15da138c0608cd7022b23944d240c1892607bc1d6802b1c1a15e4672833d02420452025c0a10096048405b801102420e7420a8a1f1e420f740e4872b097a254205bc497096a0cf41be404b814204b409083ab09c6030402583330ada02dc66a404b800615b45738cb702ea012a060c0030182124c0e48853082a138c1dd8e0b026e04fe46e879103c2) (ReplayFast.packedGroup 6 0x32ba035c001197901a60008cbe80cb0004663405b8002330202cc00115a1015e0008cc480a700045d6404f80023422021c0011a3d01060008c46807b000462d403580022daa013c001172d00960008bfe803f00045d2401d80022fc2009c001182100460008a6280130004004801314c62d640198011003e303c00e8c130a2a00945f8833f153e2f440ba8fe117fe0da41f983e500d603fc4fa4025800211ec24b8153182e3f840148bd0803f00040198a5f14c6072409f800114c6297c20a84930042304c4298bd1003e0e92010c39d0e5603c4217401f8a2a0ee410581ed0542078c0414011802600840008a5f14c6007460981c9002204fc00f401180022fc419f8c0f0772298c2a7847b092e305c323801117a205d47f08bff06d20fcc23583e513f1007e000801d182614546078b5900660ee4531854f17e20cfc00f8c170c8e12140088bd102ea2ffc1b48776803f00041d28121067a007c0448bd0803b00040908a5f14c612d400e402180260004429841514be298c0e4802501020082012c121073a07dc25e8f7f1e4200947aa402180020e944298bd1092604845ac80330772304c28a801f0ad6305a00fc1c9067a32340b7823103d204bc1028287010d007601a8c168027074c02b8001011e074c7378a5f14c62ffc09080df065200841358169181e305c09783b0801300040048803181900266be80011822048400481f700250026000800880270a042b78c168007048400140098ad2304a001c26b1cf10006000808f0006000400281bd038e00f2001c00304d2200c0098001011e002453d81c700b230ac2b88c311ce2010a009c0090245000e00480010006017465b40098012017400040098012004c1348009000632cc00e801f00062b2400081c7075a023c241836d197239c402083c101163ab200ec1ef0011004e000816b001209a4004801300060db465c8001011e0074057401f8006029a009c0090006019405f400990060022008c41100210026004804f003e009c1d680530002023c02c81d309c60004047806900de004c550805a80d30004600846101f62f4a029c04f0002023c0b581d30ada15e406f81210de61de400b803b007230d45458e711d11009e1d6800100da01a40298c19004e03ec5ea406d8002023c02840538002023c537816b03a6014c6138e71008208c41078e1901ca005c030c12101c5014e0008a6f011e05ac0e9856b004230a200fc04f0002007c049404f8002071c047803d858a0002004c8030011007e0e7811a8013013c19f80030002007c01e86b5075a30047dd88fd0e7a04bc3a3871b17020b24004403d809e0004047801f038e01843798053007a000c602865d03ae12241eb88c280c3000c0008c0100bb00f437940538002047c02985951ccd013e00f804f00022964029c16b0029013e5f98bdf0ada2fec1d6800f0af22f3450d8bfc809704ac1204043807a05ac04781c701ca14cc70c401f8002007c01e83bb01aa0ca2020c041038e05ac04783391c26085c0df8e188083071c0b5808f1dee381404d401f800239bc0018a5b065100760e98e71067a2c7424a837d03a2083c2f28e18802b023c1998aa9023e037c0a08dd7002e093a004cf6b179d001e22d82df1f85000600481f90002002400f8007003a0054093800503f62ba414080e70ae2010a00ac0030029007600e8b9b00062e646e38b56803b000c5cc8b57005e0f5c244801d0e9609ba008c5150ea2118a000c00903f2002400f8007001a0004008800504d2010403e8a2302e901061d6885301420212008c04103f6004431c838515d2010c1d684e300a61cf43858116802300445ad8b6310a601e2008c11110a607ec19981010062138c06880108003001c00f800900960004002826916a20eb402780850822120c046404f800e007c004804b000200141348061001a001c00f800900960004249800500ba2d82000c041024e18e457481fb05020eb4027804300a61cf439d871b0e16356410a800116b9014e2b883c1177e121c5e5404b803e001c025800500fa00141348b51081e0eb4244808c8097007c00380410012007c003804f023e076c02583a303f600bc0298bb702e2372c036406184d20afc025404184d2276c5b1401596ae002c5cf4009803e001c02080150012043c030826916c20a34089833d092e022620d8e9f15d637fa042cb5d00162ef2030c41b022628b402180050111010e0188060801301046be8015003e001c0048b6700d202141d48411000a2e0c28c809f0991002600a8041003e001c006804316a22d7415083a9082204cc0048b63000a2d840f6851709921b8437b89d101ed002620883a90a32082c26486d70dc20022021c04304d207dc0f585b5094e24540084043820a05ca00ac041082a124c00a8043022604f407e894b1fb20274677819f08ea11cc1c68786802b010400f800d014a3a3c1808015155d029600f8007010a2d4c00280531705010e0208d7d000e010c020801f001a002c06c84930ada2d8c02ec1790519010e0208d7d0082007c003800d008609a45b04043873a00142498415024210bc7908df307ba18846c881f7014a0e341dd872b00ba137c02185a2814b07dc1ce84151c1603c4395823906e220a43f282c1109501760018a348083200c020801f000e01f4042805d10a609a45ae83ad0143)) (q (ReplayFast.packedGroup 5 0x9fa00ac02b0c1e0262003c1ed0c161d9a001c01f004200ac0198003084e00540038ea91c621c8c081810b0d7e02a4023879104aa034c0f84007803e00840158033001a000c00383b9041601a402c8d8300e61b3c36880411c9e1ca4031809700ce20e4085806d01f202a2010c01f00060054003854f00120204041833f005e0f5c23e8519149a0ed405f80a8803f007c0018015000e185404287e90039007e00a854f0c2a026c004c08f037a0b6a001c0090042000c0148027003d00a6006801503ee001c0908142804f0d9401840218006002459982da8007000c0358081000e01a400a820b16f21b44394883900da01640fb812105020194242802902ea0102001c02100d600340014021800e01a200ac803002a008419f8007004e09a40428009013a102c754851503ca1c62013c0890135008619f8007011e09a40428009013a102c23e83d70a2a07941da87190c12183c0eb808d01520cd40094015801a01bc00e803700de145400e800700d2071c00a806b00420464054402188fa102c0668745112e01740364015800e01a4001c08f00b206dc001805d008211ec0d3806c800f200c05980211666005401080b3001a00d41eb8e8b0e321c941b880550a9e00c40fb8e970122009c1dd8d69130a1e44003845b0c4603b41ae402786ca009a048c015004202cc01a83d71d161c8c36580a902163ea202ac02104d202ca010c00d0166005402a805901020244010806b03b600ac229819d012900860fb84bd1bfa124c010409181660054040802b00de3bbc739401590060052001c08f0005013613a804c80ef043403b403580aa00c4134885306ca00bc00f803504162ba404880a880ab0154040802b10a602d4020405586e201ac4298121008200dc037839d15d237cc05480af1b2204144ae40378162020200ac0b3001a0b6c05c8b33084e0ee42a78059011e1ad40de806d00de00dc28a8853002a0104054800100a902e65998059065201aa059c0b9016502fe3038790816702cc00440b980ba002458a800d0772153c008808f037a02744298015016f024c00780a8816b3bbc0b840b3813600747548719067e0ee44298093081e3be2058c02b0849025677780668117183c098804681130224005808080b7016c005808a8013200c0438d7d001100060008094815f00040dc407b800201ea055c0011a3502a600083a4814f000452f40a580022972050c0011829027e0008a60813b0004609409b80022d62049c00117a102360008c168117000468a408980022eaa043c001181902160008c0e810700045d3408180022e2203ec001159501e60008ace80df0004661406d8002) (ReplayFast.packedGroup 4 0x24c0758966800f00b401987190e46356439286bf1ea6357c7ed8e9500920c1c05e820701ae3592000c1c90a2e0cfc05380110066133c00384a703c2142c000812102ea024c54f8085009a2b8c15180a2800f072428b802d069a1c643918d590d7e3a5406980070002047c0624007899e1acc28b802d014e004409081750942024c0ff8085009a2b8c15184930046023414880071c0e02a410c8fdd1a79007e0e48517003a00b40538011008a39c455080a9003e129c0008021007d0006054833f010e0f5c754860f0e321c7c48486f5010a214c0498001046900860e48e710242008464580ad032605ec3c740219ce20cf475385e5092e083c03f401f83da145c0538011000e1d9c046860f1d4e021c10781210f1e1de200bc09d0a2e003c00e802d0066138c6b887230d7e005c0f680a9023e01240d88240802f35c438c87250e4211dc2558539002e15d43038025011a28c42878084802f35c439084770e3212ac19f80110a7215d4303808d0f22143c05480850c1e0edc6d4808702ea024a007c01f011209a4037805901be003404780f500b61ad40e9806d0e6a39c41d98017007600e474e805900a21bbc03080a90082003c035401f813a026c047801f010e03d400986b5004a0ecc02880fb016d007e04d808f014e004407a801303a6))) (q (q (ReplayFast.packedGroup 3 0x18c4298423012e04e40388f068027133c35983bd00b200340908175094201040ff8069009a124c148855f1c0e195c10c807480230164006802b154239c4054801100d6022c0208423027204ea008caa1015201640908175008202bc16e810511bd001e015806f1ce61b1435e8e0303621b2423b81ef0a2e011402d8371000e01ac00a80a9023e0902003c3bd00b20484025817501520104057810500be2572000c00f003a00b419f809d014a027c05380110066011400b80130392007c000802506d20ecc0038ea906960d3404384a70242143426284d113061c9c3968f4d0d7e1b5c2048e9517c63d4c03b83f90192) (ReplayFast.packedGroup 2 0x4055805700160282000c0051006003c000826900de07bc69980d3005609a40378e730d8a1af40198e030d821c94727807d00f2001c036801b0175001e015826900de39cc36286bd0066380c0d886c70dea1b046ac80070022004c035800d023e0434054808b0081003602c800d00560314054808b0082)) (q (ReplayFast.packedGroup 1 0x240278ea91c621c8c083810b0d7e00f40548b1f1d2900260fb84e30c2a02840908281008600642ee89b500f618e43c8400780020024002c8030006) (ReplayFast.packedGroup 0 0xc000800700a6015c01680050c2a028401884e306e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26162 : (runProg 6 (evenMask 217) (s26162,get4 s26162 0) p26162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s26162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1139 82),(R Z5774 u36 36),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u44 Z2235 44),Z7003,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4564 u36 36),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1396 27),Z6095,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,Z7699,Z2438,Z2438⟩,(R u56 Z3279 56)⟩,⟨⟨Z670,(R (R Z4828 u8 8) u36 36),Z670,Z670⟩,⟨(R u27 Z1558 27),Z6580,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2687,Z7794,Z2687,Z2687⟩,Z3574⟩,⟨⟨(R u82 Z913 82),Z5191,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1890 101),Z6836,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2915 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1238 88),Z5954,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2317 101),Z7026,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192⟩,⟨⟨(R u74 Z491 74),Z4620,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u21 Z1455 21),(R Z6501 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z7726,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4888 u8 8),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1606,(R Z6627 u104 104),Z1606,Z1606⟩,⟨(R u101 Z2734 101),Z7833,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3639⟩,⟨⟨(R u91 Z970 91),Z5436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),Z6854,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2944 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6018,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,Z7351,Z2368,Z2368⟩,Z3208⟩,⟨⟨(R u91 Z544 91),Z4676,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1508,Z6530,Z1508,Z1508⟩,⟨(R u82 Z2585 82),(R (R Z7744 u98 98) u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3372⟩,⟨⟨(R u80 Z760 80),Z5076,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6692,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2798,Z3692⟩,⟨⟨(R u88 Z1021 88),Z5587,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6877,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2978 121),Z4080⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4514 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1371 27),(R Z6071 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2404,Z7385,Z2404,Z2404⟩,Z3260⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R (R Z4758 u8 8) u36 36),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1530,(R Z6557 u98 98),Z1530,Z1530⟩,⟨Z2646,(R Z7766 u98 98),Z2646,Z2646⟩,Z3449⟩,⟨⟨(R u80 Z820 80),Z5135,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1814,Z6728,Z1814,Z1814⟩,(R Z2854 u120 120),Z3784⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5718,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6983,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3089,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4268,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z5789,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨Z2276,Z7007,Z2276,Z2276⟩,Z3172⟩,⟨⟨(R u80 Z390 80),(R Z4578 u36 36),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1401 27),Z6099,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2446 44),(R Z7707 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3283⟩,⟨⟨Z681,(R Z4846 u8 8),Z681,Z681⟩,⟨(R u27 Z1571 27),(R Z6605 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2694 u120 120),(R Z7806 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3602⟩,⟨⟨(R u82 Z922 82),(R Z5317 u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1894 101),(R (R Z6840 u98 98) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2930 121),Z3864⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4330 u36 36),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u88 Z1248 88),Z5968,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2330,Z7030,Z2330,Z2330⟩,Z3196⟩,⟨⟨(R u74 Z501 74),Z4640,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1495 u85 85),Z6511,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2547,Z7730,Z2547,Z2547⟩,Z3317⟩,⟨⟨(R u74 Z715 74),(R Z4901 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6660,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u56 Z2754 56),Z7838,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3645⟩,⟨⟨(R u91 Z979 91),Z5452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),(R Z6859 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2949 57),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4472,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z6026,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2377,(R Z7356 u98 98),Z2377,Z2377⟩,Z3233⟩,⟨⟨(R u91 Z554 91),Z4688,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1512,(R Z6536 u98 98),Z1512,Z1512⟩,⟨Z2616,(R Z7754 u98 98),Z2616,Z2616⟩,Z3378⟩,⟨⟨(R u80 Z807 80),Z5085,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6701,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2802 u120 120),Z3745⟩,⟨⟨(R u88 (R u82 Z1028 82) 88),(R Z5612 u36 36),(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u121 Z2093 121),Z6882,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121),Z4092⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4526,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z6079,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z7394,Z2415,Z2415⟩,Z3265⟩,⟨⟨Z621,(R Z4765 u8 8),Z621,Z621⟩,⟨Z1539,(R Z6561 u98 98),Z1539,Z1539⟩,⟨(R u56 Z2652 56),(R Z7771 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3509⟩,⟨⟨(R u80 Z824 80),(R Z5150 u36 36),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6769 u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u56 Z2860 56),Z3816⟩,⟨⟨Z1095,Z5737,Z1095,Z1095⟩,⟨Z2211,Z6988,Z2211,Z2211⟩,Z3100,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4280,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1183 88),Z5850,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z2291 37),(R Z7012 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3179⟩,⟨⟨Z406,Z4592,Z406,Z406⟩,⟨(R u91 Z1421 91),(R Z6255 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R Z7711 u104 104),Z2464,Z2464⟩,Z3294⟩,⟨⟨(R u80 Z700 80),(R Z4858 u8 8),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1586 91),(R Z6616 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2699 u120 120),(R Z7810 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3615⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z5377 u36 36),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u101 Z1898 101),(R Z6845 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121),Z3875⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R (R u88 Z1252 88) u120 120),Z5993,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2345,Z7034,Z2345,Z2345⟩,Z3200⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4652,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1500,Z6518,Z1500,Z1500⟩,⟨(R Z2564 u18 18),(R Z7735 u98 98),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3326⟩,⟨⟨Z737,(R Z5018 u36 36),Z737,Z737⟩,⟨(R u88 Z1643 88),Z6669,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u56 Z2764 56),Z7846,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3663⟩,⟨⟨Z989,(R Z5464 u36 36),Z989,Z989⟩,⟨(R u37 Z1970 37),Z6869,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z185,Z4488,Z185,Z185⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6060,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2381,(R Z7361 u98 98),Z2381,Z2381⟩,Z3245⟩,⟨⟨Z560,Z4704,Z560,Z560⟩,⟨Z1516,(R (R Z6540 u98 98) u104 104),Z1516,Z1516⟩,⟨Z2627,(R Z7758 u98 98),Z2627,Z2627⟩,Z3385⟩,⟨⟨(R u80 Z811 80),(R Z5092 u36 36),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1786 u36 36),Z6715,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u56 Z2811 56),Z3752⟩,⟨⟨(R u88 Z1033 88),Z5635,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2117,(R Z6924 u104 104),Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57),Z4104⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4536,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1385 91),Z6086,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,(R (R Z7689 u98 98) u104 104),Z2430,Z2430⟩,Z3270⟩,⟨⟨(R Z640 u5 5),(R Z4794 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1546,(R Z6565 u98 98),Z1546,Z1546⟩,⟨(R u56 Z2660 56),(R Z7775 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3519⟩,⟨⟨(R u80 Z828 80),Z5158,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6776,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u56 Z2865 56),Z3829⟩,⟨⟨Z1115,(R Z5754 u36 36),Z1115,Z1115⟩,⟨(R Z2220 u108 108),(R (R Z6993 u98 98) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3105,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1230 88),Z5872,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u101 Z2310 101),Z7022,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3184⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4600,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1429 91),Z6285,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7722,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3302⟩,⟨⟨(R u74 Z704 74),(R (R Z4865 u8 8) u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1596 91),(R Z6621 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7814 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3632⟩,⟨⟨(R u27 Z941 27),Z5409,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),Z6850,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2940 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4398,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5998 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),Z7344,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3204⟩,⟨⟨(R u27 Z518 27),Z4668,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z6523,Z1504,Z1504⟩,⟨(R u82 Z2574 82),(R Z7739 u98 98),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3351⟩,⟨⟨(R u80 Z751 80),Z5026,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6678,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2778 u38 38),Z7851,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩,⟨⟨(R (R Z1015 u18 18) u24 24),Z5492,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6873,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2974 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4504,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6064 u98 98),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2389,(R Z7374 u104 104),Z2389,Z2389⟩,Z3252⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4728,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1520,(R Z6548 u98 98),Z1520,Z1520⟩,⟨Z2641,(R Z7762 u98 98),Z2641,Z2641⟩,Z3403⟩,⟨⟨(R u80 Z815 80),Z5120,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1799,(R Z6723 u104 104),Z1799,Z1799⟩,Z2850,Z3757⟩,⟨⟨(R u21 Z1046 21),(R Z5710 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u44 Z2131 44),Z6929,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4126⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4552,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1390 91),Z6091,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,(R Z7694 u98 98),Z2434,Z2434⟩,Z3274⟩,⟨⟨Z665,(R Z4806 u8 8),Z665,Z665⟩,⟨Z1550,(R Z6569 u104 104),Z1550,Z1550⟩,⟨Z2676,Z7787,Z2676,Z2676⟩,Z3564⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5177,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1883 37),(R Z6831 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u56 Z2873 56),Z3839⟩,⟨⟨(R u88 Z1135 88),(R Z5767 u36 36),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2227 44),(R Z6998 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3132 121),Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4230,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1140 82),(R Z5776 u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2236 44),Z7004,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4568 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1398 27),Z6096,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),Z7701,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3280⟩,⟨⟨Z671,(R Z4831 u8 8),Z671,Z671⟩,⟨(R u27 Z1559 27),Z6584,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2688,(R Z7803 u104 104),Z2688,Z2688⟩,Z3575⟩,⟨⟨(R u82 Z914 82),Z5278,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 Z1891 101),Z6837,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2916 57),Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1239 88),Z5956,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u101 Z2320 101),Z7027,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193⟩,⟨⟨(R u74 Z495 74),Z4624,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1470,(R Z6502 u104 104),Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z7727,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u80 Z711 80),(R Z4889 u8 8),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1628 u24 24),(R Z6628 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 Z2738 101),Z7834,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3641⟩,⟨⟨(R u91 Z971 91),Z5441,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6855,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u121 Z2945 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4432 u36 36),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6020,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,Z7352,Z2371,Z2371⟩,Z3209⟩,⟨⟨(R u91 Z546 91),Z4682,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1509,Z6532,Z1509,Z1509⟩,⟨(R Z2588 u98 98),(R (R Z7745 u98 98) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3373⟩,⟨⟨(R Z776 u71 71),(R Z5078 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6695,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2799,Z3696⟩,⟨⟨(R u88 Z1022 88),Z5596,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u57 Z2067 57),Z6878,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121),(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4516 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),(R Z6072 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,Z7386,Z2406,Z2406⟩,Z3262⟩,⟨⟨(R u74 Z605 74),(R Z4759 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1531,(R Z6558 u98 98),Z1531,Z1531⟩,⟨Z2647,(R Z7767 u98 98),Z2647,Z2647⟩,Z3460⟩,⟨⟨(R u80 Z821 80),Z5141,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1817,Z6729,Z1817,Z1817⟩,(R Z2855 u120 120),Z3786⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5725,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2170,(R Z6984 u104 104),Z2170,Z2170⟩,Z3093,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4272,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z5793,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 Z2278 37),Z7008,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3173⟩,⟨⟨(R u88 Z391 88),(R Z4580 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1402 27),Z6100,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2447 44),(R Z7708 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u56 Z3284 56)⟩,⟨⟨Z691,(R (R Z4849 u8 8) u36 36),Z691,Z691⟩,⟨(R u27 Z1572 27),(R Z6606 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2695 u120 120),(R Z7807 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3603⟩,⟨⟨(R u82 Z924 82),(R Z5342 u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1895 101),(R Z6842 u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4332 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5986,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2333,Z7031,Z2333,Z2333⟩,Z3197⟩,⟨⟨(R u74 Z504 74),Z4644,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1496,Z6513,Z1496,Z1496⟩,⟨Z2553,Z7731,Z2553,Z2553⟩,Z3319⟩,⟨⟨(R u74 Z716 74),(R Z4902 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6661,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u56 Z2755 56),Z7839,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3647⟩,⟨⟨(R u91 Z980 91),(R Z5454 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),(R Z6860 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2950 57),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4474 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1331 u10 10) u18 18),Z6038,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2378,(R Z7358 u98 98),Z2378,Z2378⟩,Z3234⟩,⟨⟨(R u91 Z555 91),Z4690,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,(R (R Z6537 u98 98) u104 104),Z1513,Z1513⟩,⟨Z2621,(R Z7755 u98 98),Z2621,Z2621⟩,Z3380⟩,⟨⟨(R u80 Z808 80),Z5089,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6706,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2803 u120 120),Z3746⟩,⟨⟨(R u82 Z1029 82),(R Z5616 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2096 121),Z6883,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4096⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4528,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z6080,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z7396,Z2418,Z2418⟩,(R u56 Z3266 56)⟩,⟨⟨Z622,(R Z4767 u8 8),Z622,Z622⟩,⟨Z1541,(R Z6562 u98 98),Z1541,Z1541⟩,⟨(R u56 Z2654 56),(R Z7772 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3510⟩,⟨⟨(R u80 Z825 80),(R Z5154 u36 36),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6771 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u56 Z2861 56),Z3823⟩,⟨⟨(R u21 Z1103 21),Z5750,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2214,Z6989,Z2214,Z2214⟩,(R Z3101 u108 108),Z4156⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4284,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5851,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2296 37),(R Z7013 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3180⟩,⟨⟨(R Z429 u10 10),Z4594,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1423 91),(R Z6261 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u80 Z2465 80),Z7718,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3296⟩,⟨⟨(R u80 Z701 80),(R (R Z4861 u8 8) u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1590 91),(R Z6617 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R Z7811 u104 104),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z5379 u36 36),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u101 Z1899 101),(R Z6846 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2935 121),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u88 Z1253 88) u120 120),Z5994,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2348,Z7035,Z2348,Z2348⟩,Z3201⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4662,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1501,Z6519,Z1501,Z1501⟩,⟨(R Z2567 u18 18),(R Z7736 u98 98),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3327⟩,⟨⟨(R u7 Z739 7),(R Z5020 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6673,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u56 Z2766 56),Z7847,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3665⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R Z5465 u36 36),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6870,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u57 Z2954 57),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨Z186,Z4490,Z186,Z186⟩,⟨(R u82 Z1348 82),(R Z6061 u98 98),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2382,(R Z7371 u104 104),Z2382,Z2382⟩,Z3246⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨Z1517,(R Z6545 u98 98),Z1517,Z1517⟩,⟨Z2630,(R Z7759 u98 98),Z2630,Z2630⟩,Z3386⟩,⟨⟨(R u80 Z812 80),Z5100,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1787 u36 36),Z6720,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2813 56),Z3753⟩,⟨⟨(R u88 Z1034 88),Z5636,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2119 44),Z6926,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4112⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4542,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1387 91),Z6088,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,(R Z7691 u98 98),Z2431,Z2431⟩,Z3271⟩,⟨⟨(R Z642 u5 5),(R Z4796 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1547,(R Z6566 u98 98),Z1547,Z1547⟩,⟨Z2662,Z7783,Z2662,Z2662⟩,Z3521⟩,⟨⟨(R u80 Z829 80),Z5165,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u37 Z1879 37),Z6777,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2867 56),Z3830⟩,⟨⟨(R u88 (R u82 Z1132 82) 88),(R Z5760 u36 36),(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,⟨(R Z2221 u108 108),(R Z6995 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3106 57),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1232 88),Z5918,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2311 101),Z7023,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3186⟩,⟨⟨(R u65 Z443 65),Z4604,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),(R Z6494 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z7723,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨Z707,(R (R Z4866 u8 8) u36 36),Z707,Z707⟩,⟨(R u91 Z1597 91),(R Z6622 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7815 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3633⟩,⟨⟨(R u27 Z945 27),Z5431,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1904 101),Z6851,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2941 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6000 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R Z7345 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3205⟩,⟨⟨(R u27 Z522 27),Z4670,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,Z6524,Z1505,Z1505⟩,⟨Z2578,(R Z7740 u98 98),Z2578,Z2578⟩,Z3352⟩,⟨⟨(R u80 Z753 80),Z5029,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 Z1650 88),Z6681,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2784,Z7852,Z2784,Z2784⟩,Z3689⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),Z5493,(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R u101 Z1995 101),Z6874,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4506,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1363 27),Z6068,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2392,(R Z7375 u104 104),Z2392,Z2392⟩,Z3257⟩,⟨⟨(R u74 Z593 74),Z4732,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1521,(R Z6550 u98 98),Z1521,Z1521⟩,⟨Z2642,(R Z7763 u98 98),Z2642,Z2642⟩,Z3441⟩,⟨⟨(R u80 Z817 80),Z5127,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1801,Z6725,Z1801,Z1801⟩,Z2851,Z3776⟩,⟨⟨(R u21 Z1049 21),(R Z5711 u36 36),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z2134,Z6930,Z2134,Z2134⟩,Z3052,Z4128⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4554 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1391 91),Z6092,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,(R Z7695 u98 98),Z2435,Z2435⟩,(R u56 Z3275 56)⟩,⟨⟨Z666,(R Z4810 u8 8),Z666,Z666⟩,⟨Z1551,(R Z6570 u104 104),Z1551,Z1551⟩,⟨Z2677,Z7788,Z2677,Z2677⟩,Z3566⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5180,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1885 37),Z6833,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2876 56),Z3841⟩,⟨⟨(R u88 Z1136 88),(R Z5771 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2229 44),(R Z6999 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3136 121),Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,(R Z5780 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2239 44),Z7005,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4570 u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1399 27),Z6097,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z7704,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u56 Z3281 56)⟩,⟨⟨Z679,(R (R Z4839 u8 8) u36 36),Z679,Z679⟩,⟨(R u27 Z1560 27),Z6598,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2689,(R Z7804 u104 104),Z2689,Z2689⟩,Z3591⟩,⟨⟨(R u82 Z918 82),Z5285,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1892 101),Z6838,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2923 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1241 88),Z5965,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u101 Z2322 101),Z7028,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3194⟩,⟨⟨(R u74 Z497 74),Z4628,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1476,(R Z6504 u104 104),Z1476,Z1476⟩,⟨Z2537,Z7728,Z2537,Z2537⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z712 80),(R Z4891 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1629 u16 16),Z6657,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u101 Z2740 101),Z7836,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3642⟩,⟨⟨(R u91 Z973 91),Z5443,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1958,(R Z6857 u104 104),Z1958,Z1958⟩,(R u57 Z2947 57),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z141,Z4446,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6021,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R Z7353 u98 98),Z2374,Z2374⟩,Z3210⟩,⟨⟨(R u91 Z548 91),Z4684,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R Z6533 u98 98),Z1510,Z1510⟩,⟨Z2594,(R (R Z7746 u98 98) u104 104),Z2594,Z2594⟩,Z3375⟩,⟨⟨(R u80 Z805 80),Z5082,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6696,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2800 u120 120),Z3742⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),Z5601,(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R u57 Z2070 57),Z6879,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2980 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z247,Z4520,Z247,Z247⟩,⟨(R u91 Z1378 91),Z6077,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,Z7387,Z2407,Z2407⟩,Z3263⟩,⟨⟨(R u80 Z608 80),(R Z4760 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1533,(R Z6559 u98 98),Z1533,Z1533⟩,⟨(R u56 Z2648 56),(R Z7768 u98 98),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3463⟩,⟨⟨(R u80 Z822 80),(R Z5148 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1854,Z6730,Z1854,Z1854⟩,(R Z2856 u120 120),Z3787⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5735,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2175 44),Z6986,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3096,(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4274 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1167 7),Z5799,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 Z2284 37),(R Z7010 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R Z4584 u36 36),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u27 Z1403 27),Z6249,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2449,(R Z7709 u104 104),Z2449,Z2449⟩,Z3291⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z4856 u8 8),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1580 91),(R Z6607 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2696 u120 120),(R Z7808 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3613⟩,⟨⟨(R u82 Z927 82),(R Z5363 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1896 101),(R Z6843 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4346,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z5990 u98 98),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2341,Z7032,Z2341,Z2341⟩,Z3198⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4648,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1498 u85 85),Z6515,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2558,Z7732,Z2558,Z2558⟩,Z3321⟩,⟨⟨Z717,(R Z5013 u36 36),Z717,Z717⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6662,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2758,Z7842,Z2758,Z2758⟩,Z3651⟩,⟨⟨(R u91 Z982 91),Z5457,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z6861 u104 104),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u57 Z2951 57),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4476 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1344 82),Z6040,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2379,(R Z7359 u98 98),Z2379,Z2379⟩,Z3239⟩,⟨⟨(R u91 Z557 91),Z4692,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1514,(R (R Z6538 u98 98) u104 104),Z1514,Z1514⟩,⟨Z2623,(R Z7756 u98 98),Z2623,Z2623⟩,Z3382⟩,⟨⟨(R u80 Z809 80),Z5090,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6709,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2805 u120 120),Z3749⟩,⟨⟨(R u82 Z1030 82),Z5618,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u121 Z2106 121),(R Z6922 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4098⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4530,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1383 91),Z6082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,Z7397,Z2427,Z2427⟩,Z3268⟩,⟨⟨Z628,(R (R Z4789 u8 8) u36 36),Z628,Z628⟩,⟨Z1542,(R Z6563 u98 98),Z1542,Z1542⟩,⟨Z2656,(R Z7773 u104 104),Z2656,Z2656⟩,Z3512⟩,⟨⟨(R u80 Z826 80),(R Z5155 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6773,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u56 Z2862 56),Z3826⟩,⟨⟨(R u21 Z1104 21),Z5751,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2217 u108 108),Z6991,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3102 u108 108),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4288,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),Z5852,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2304 101),(R Z7014 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3181⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4596,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1424 91),(R Z6264 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u80 Z2471 80),Z7720,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3297⟩,⟨⟨(R u74 Z702 74),(R (R Z4862 u8 8) u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1591 91),(R Z6618 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R Z7812 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z5403,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u101 Z1901 101),(R Z6847 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2937 121),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4368,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5996,Z1254,Z1254⟩,⟨(R Z2350 u38 38),Z7036,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3202⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4664,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1502,Z6520,Z1502,Z1502⟩,⟨Z2568,(R Z7737 u98 98),Z2568,Z2568⟩,Z3339⟩,⟨⟨Z740,Z5021,Z740,Z740⟩,⟨(R u88 Z1647 88),Z6675,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u56 Z2768 56),Z7848,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3666⟩,⟨⟨(R (R Z1012 u18 18) u24 24),(R Z5470 u36 36),(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨(R u37 Z1972 37),Z6871,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2956 57),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z187,Z4492,Z187,Z187⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z6062 u98 98),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2383,(R Z7372 u104 104),Z2383,Z2383⟩,Z3247⟩,⟨⟨(R u44 Z574 44),Z4724,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1518,(R Z6546 u98 98),Z1518,Z1518⟩,⟨Z2632,(R Z7760 u98 98),Z2632,Z2632⟩,Z3388⟩,⟨⟨(R u80 Z813 80),Z5115,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1788 u36 36),(R Z6721 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 Z2815 56),Z3754⟩,⟨⟨(R u21 Z1043 21),Z5661,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2122,Z6927,Z2122,Z2122⟩,(R u121 (R u91 Z3038 91) 121),Z4116⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4544,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1388 91),Z6089,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R Z7692 u98 98),Z2432,Z2432⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z643 u5 5),(R Z4797 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1548,(R Z6567 u98 98),Z1548,Z1548⟩,⟨(R u56 Z2665 56),Z7784,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3524⟩,⟨⟨Z830,Z5175,Z830,Z830⟩,⟨(R u37 Z1880 37),Z6778,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2870 56),Z3835⟩,⟨⟨(R u88 (R u82 Z1133 82) 88),(R Z5761 u36 36),(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨(R u44 Z2224 44),(R Z6996 u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3112 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1233 88),Z5930,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u101 Z2313 101),Z7024,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3187⟩,⟨⟨(R u65 Z450 65),Z4614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1446,(R Z6496 u98 98),Z1446,Z1446⟩,⟨(R u57 Z2493 57),Z7724,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3309⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4886 u8 8),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u91 Z1598 91),(R Z6625 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2729 101),(R Z7816 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3635⟩,⟨⟨(R u27 Z954 27),Z5432,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),Z6852,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4416,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6005,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2355 u38 38),Z7349,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3206⟩,⟨⟨(R u27 Z531 27),Z4672,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,Z6525,Z1506,Z1506⟩,⟨(R u82 Z2580 82),(R (R Z7742 u98 98) u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3353⟩,⟨⟨(R u80 Z754 80),Z5033,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6689,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,Z2796,Z3690⟩,⟨⟨(R u82 Z1018 82),Z5507,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1996 101),Z6875,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121),Z4052⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4508,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1364 27),(R Z6069 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2395,(R Z7376 u104 104),Z2395,Z2395⟩,Z3258⟩,⟨⟨(R u80 Z596 80),(R Z4748 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1524,(R Z6554 u98 98),Z1524,Z1524⟩,⟨Z2644,(R Z7764 u98 98),Z2644,Z2644⟩,Z3446⟩,⟨⟨(R u80 Z818 80),(R Z5128 u36 36),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1812,Z6726,Z1812,Z1812⟩,Z2852,Z3778⟩,⟨⟨(R u21 Z1055 21),(R Z5714 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u74 Z2150 74),Z6931,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u44 Z3069 44),Z4130⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4556 u36 36),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u91 Z1393 91),Z6093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2436 44),(R Z7696 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3277⟩,⟨⟨Z668,(R Z4823 u8 8),Z668,Z668⟩,⟨Z1552,(R Z6571 u104 104),Z1552,Z1552⟩,⟨Z2681,Z7789,Z2681,Z2681⟩,Z3570⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5184,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6834,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u56 (R Z2881 u24 24) 56),Z3854⟩,⟨⟨(R u88 Z1137 88),(R Z5772 u36 36),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2230 44),(R Z7000 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3137 121),Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4250,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z5787 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2242 44),Z7006,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3158⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4572 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1400 27),Z6098,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,(R Z7706 u104 104),Z2443,Z2443⟩,(R u56 Z3282 56)⟩,⟨⟨Z680,(R Z4842 u8 8),Z680,Z680⟩,⟨(R u27 Z1570 27),Z6600,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2693,(R Z7805 u104 104),Z2693,Z2693⟩,Z3598⟩,⟨⟨(R u82 Z920 82),Z5295,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1893 101),(R Z6839 u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2929 57),Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1244 88),Z5966,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2329,Z7029,Z2329,Z2329⟩,Z3195⟩,⟨⟨(R u74 Z498 74),Z4632,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1494 u85 85),Z6509,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,Z7729,Z2541,Z2541⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z713 80),(R Z4895 u8 8),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6659,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2753,Z7837,Z2753,Z2753⟩,Z3644⟩,⟨⟨(R u91 Z977 91),(R Z5444 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),(R Z6858 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2948 57),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4464,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1307,Z6023,Z1307,Z1307⟩,⟨Z2376,(R (R Z7354 u98 98) u104 104),Z2376,Z2376⟩,Z3219⟩,⟨⟨(R u91 Z550 91),Z4686,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1511,(R Z6535 u98 98),Z1511,Z1511⟩,⟨Z2600,(R (R Z7747 u98 98) u104 104),Z2600,Z2600⟩,Z3376⟩,⟨⟨(R u80 Z806 80),Z5083,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6700,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2801 u120 120),Z3743⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),Z5606,(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨(R u57 Z2076 57),Z6880,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2981 121),Z4088⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4524,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z6078,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z7391,Z2414,Z2414⟩,Z3264⟩,⟨⟨Z619,(R Z4761 u8 8),Z619,Z619⟩,⟨Z1535,(R Z6560 u98 98),Z1535,Z1535⟩,⟨Z2651,(R Z7770 u104 104),Z2651,Z2651⟩,Z3508⟩,⟨⟨(R u80 Z823 80),(R Z5149 u36 36),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6768,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R Z2857 u120 120),Z3813⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5736,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2207,Z6987,Z2207,Z2207⟩,(R Z3099 u108 108),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4276 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1181 88),Z5820,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z2285 37),(R Z7011 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3178⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R Z4588 u36 36),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u27 Z1404 27),(R Z6254 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2452 44),(R Z7710 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3293⟩,⟨⟨(R u80 Z699 80),(R Z4857 u8 8),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1584 91),(R Z6608 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2698 u120 120),(R Z7809 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3614⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z5376 u36 36),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u101 Z1897 101),(R Z6844 u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2933 121),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z5992 u98 98),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2342,Z7033,Z2342,Z2342⟩,Z3199⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4650,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1499 u85 85),Z6517,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2563 u18 18),(R (R Z7733 u98 98) u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3322⟩,⟨⟨Z724,(R Z5014 u36 36),Z724,Z724⟩,⟨(R u88 Z1641 88),Z6665,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2762,Z7843,Z2762,Z2762⟩,Z3661⟩,⟨⟨Z985,Z5462,Z985,Z985⟩,⟨(R u37 Z1969 37),(R Z6862 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2952 57),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z176,Z4484,Z176,Z176⟩,⟨(R u74 Z1345 74),Z6058,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2380,(R Z7360 u98 98),Z2380,Z2380⟩,Z3240⟩,⟨⟨(R u91 Z558 91),Z4700,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,(R (R Z6539 u98 98) u104 104),Z1515,Z1515⟩,⟨Z2626,(R Z7757 u98 98),Z2626,Z2626⟩,Z3384⟩,⟨⟨(R u80 Z810 80),Z5091,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1765,Z6712,Z1765,Z1765⟩,Z2806,Z3750⟩,⟨⟨(R u88 Z1032 88),Z5625,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2112,Z6923,Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57),Z4100⟩⟩,⟨⟨⟨Z287,Z4532,Z287,Z287⟩,⟨(R u91 Z1384 91),Z6084,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z7688 u98 98),Z2429,Z2429⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z639 u5 5),(R Z4793 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1545,(R Z6564 u98 98),Z1545,Z1545⟩,⟨(R u56 Z2658 56),(R Z7774 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3517⟩,⟨⟨(R u80 Z827 80),(R Z5156 u36 36),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6775,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u56 Z2864 56),Z3828⟩,⟨⟨(R u21 Z1105 21),Z5752,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2219 u108 108),(R Z6992 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3103 u108 108),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1229 88),Z5854,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2307 101),(R Z7015 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3182⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4598,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1427 91),Z6280,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2477 80),Z7721,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3300⟩,⟨⟨(R u74 Z703 74),(R (R Z4863 u8 8) u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1592 91),(R Z6619 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7813 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5405,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u101 Z1902 101),(R Z6848 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2939 121),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4384 u36 36),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5997 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),(R Z7343 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3203⟩,⟨⟨(R u27 Z515 27),Z4666,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1503,Z6521,Z1503,Z1503⟩,⟨(R u82 Z2571 82),(R Z7738 u98 98),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3341⟩,⟨⟨(R Z747 u16 16),Z5022,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1648 80),Z6677,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2771,Z7849,Z2771,Z2771⟩,Z3668⟩,⟨⟨(R Z1014 u24 24),Z5491,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6872,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2973 121),(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4496,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1351 82),(R Z6063 u98 98),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2386,(R Z7373 u104 104),Z2386,Z2386⟩,Z3251⟩,⟨⟨(R u44 Z585 44),Z4726,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1519,(R Z6547 u98 98),Z1519,Z1519⟩,⟨Z2639,(R Z7761 u98 98),Z2639,Z2639⟩,Z3390⟩,⟨⟨(R u80 Z814 80),Z5116,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1797,Z6722,Z1797,Z1797⟩,Z2824,Z3756⟩,⟨⟨(R u21 Z1044 21),(R Z5667 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2128 44),Z6928,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4120⟩⟩,⟨⟨⟨Z297,Z4548,Z297,Z297⟩,⟨(R u91 Z1389 91),Z6090,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,(R Z7693 u98 98),Z2433,Z2433⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z644 u5 5),(R (R Z4803 u8 8) u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1549,(R Z6568 u98 98),Z1549,Z1549⟩,⟨Z2675,Z7786,Z2675,Z2675⟩,Z3525⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5176,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1882 37),(R Z6829 u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u56 Z2871 56),Z3837⟩,⟨⟨(R u88 (R u82 Z1134 82) 88),(R Z5765 u36 36),(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R u44 Z2226 44),(R Z6997 u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3118 57),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1235 88),Z5946,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u101 Z2316 101),Z7025,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3188⟩,⟨⟨(R u74 Z488 74),Z4616,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1447,Z6497,Z1447,Z1447⟩,⟨(R u121 Z2516 121),Z7725,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4887 u8 8),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1603,(R Z6626 u104 104),Z1603,Z1603⟩,⟨(R u101 Z2732 101),(R Z7817 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3637⟩,⟨⟨(R u91 Z964 91),(R Z5433 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1940 101),Z6853,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2943 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z7350,Z2367,Z2367⟩,Z3207⟩,⟨⟨(R u91 Z541 91),Z4674,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1507,Z6529,Z1507,Z1507⟩,⟨(R u82 Z2582 82),(R (R Z7743 u98 98) u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3359⟩,⟨⟨(R u80 Z757 80),Z5039,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6691,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2797,Z3691⟩,⟨⟨(R u82 Z1019 82),(R Z5544 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1998 101),Z6876,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2977 121),Z4060⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4512,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1368 27),(R Z6070 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2401,Z7383,Z2401,Z2401⟩,Z3259⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z4756 u8 8),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1525,(R Z6556 u98 98),Z1525,Z1525⟩,⟨Z2645,(R Z7765 u98 98),Z2645,Z2645⟩,Z3447⟩,⟨⟨(R u80 Z819 80),Z5131,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1813,Z6727,Z1813,Z1813⟩,(R Z2853 u120 120),Z3780⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5716 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u74 Z2162 74),(R Z6982 u98 98),(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3074,Z4140⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4560 u36 36),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1395 27),Z6094,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,(R Z7697 u104 104),Z2437,Z2437⟩,(R u56 Z3278 56)⟩,⟨⟨Z669,(R Z4827 u8 8),Z669,Z669⟩,⟨(R u27 Z1554 27),(R Z6572 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2682,Z7790,Z2682,Z2682⟩,Z3572⟩,⟨⟨(R u82 Z911 82),Z5190,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1889 101),Z6835,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 (R Z2884 u24 24) 56),Z3858⟩,⟨⟨(R u82 Z1138 82),(R Z5773 u36 36),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u44 Z2233 44),(R Z7001 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3138 121),Z4192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26162 ok26162)
