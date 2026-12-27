import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s20864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530592428078) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 107761535320076) (lf 3154452519) (lf 3154452519)) (lf 1925339) (lf 17114833137)) (node (node (lf 1155085) (lf 138554572824700) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 8117360110635189665818) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 123159665344664) (lf 3375413)) (node (node (lf 2080579607) (lf 1080989265364287516) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 8117450194722365145136) (lf 1548349) (lf 1548349)) (lf 1612345298024710182) (lf 3408231)) (node (node (lf 121508719730829) (lf 78074452492296) (lf 121508719730829) (lf 121508719730829)) (lf 11806208974138999439392) (lf 1666398940121808978) (lf 107212584845336))) (node (node (node (lf 1597587) (lf 878307492936286266) (lf 1597587) (lf 1597587)) (node (lf 11879653513) (lf 8781541968785162420236) (lf 11879653513) (lf 11879653513)) (lf 16040730831) (lf 3514795)) (node (node (lf 96217938927759) (lf 1135001673762045996) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827497320592) (lf 103364830920736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332555817045) (lf 3408193)) (node (node (lf 10805780631) (lf 7822257251347178405932) (lf 10805780631) (lf 10805780631)) (node (lf 95509714830349899919622172) (lf 8117504248913009967172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15436906664) (lf 3391859)) (node (node (lf 105014166282383) (lf 87970057289736) (lf 105014166282383) (lf 105014166282383)) (lf 565315) (lf 7852564565) (lf 107212853280796))) (node (node (node (lf 2617319431) (lf 1135014321366990912) (lf 2617319431) (lf 2617319431)) (node (lf 12685025453) (lf 96766553096206) (lf 12685025453) (lf 12685025453)) (lf 8855446076609906966672) (lf 3260687)) (node (node (lf 114910844559503) (lf 1035951069262037088) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515671) (lf 8781541979780278698016) (lf 1515671) (lf 1515671)) (lf 9298167940976811344028) (lf 3162443)) (node (node (lf 981871590655615122) (lf 9372080991117006307372) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 1639378441198141484) (lf 3441021)) (node (node (lf 53330676293657) (lf 8117414143935113560072) (lf 53330676293657) (lf 53330676293657)) (lf 1630279) (lf 8523833435) (lf 1008913529518686238))) (node (node (node (lf 9740061028098481635332) (lf 117660831383638) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040468655) (lf 8117504219226196017166) (lf 16040468655) (lf 16040468655)) (lf 16443482325) (lf 3211553)) (node (node (lf 7674638256168252833928) (lf 756690507358601244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 108864805060676) (lf 12416622761) (lf 12416622761)) (lf 1843361) (lf 3391835)) (node (node (lf 33537319477261) (lf 138554572243016) (lf 33537319477261) (lf 33537319477261)) (lf 17114341567) (lf 9372026984762365821102) (lf 107215269789760)) (node (node (lf 106113677893777) (lf 78074720927756) (lf 106113677893777) (lf 106113677893777)) (lf 1477224663142154248) (lf 16980599005) (lf 1135014319756378152)))) (node (node (node (node (lf 155655) (lf 1135014320159031342) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1146892) (lf 11745435815) (lf 11745435815)) (lf 14027432077) (lf 16980517089)) (node (node (lf 9887652997285959254020) (lf 85771571232796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524493969) (lf 7305793443383040573466) (lf 97318524493969) (lf 97318524493969)) (lf 1794139) (lf 3359031)) (node (node (lf 10671562903) (lf 131951999123486) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 108863462883376) (lf 33539064504365) (lf 33539064504365)) (lf 16040911047) (lf 3539303)) (node (node (lf 990895282651873420) (lf 8117206978352254140424) (lf 990895282651873420) (lf 990895282651873420)) (lf 12953575601) (lf 2056419) (lf 131951596077067))) (node (node (node (lf 872488965) (lf 1026927929907249210) (lf 872488965) (lf 872488965)) (node (lf 15772016813) (lf 130851279847436) (lf 15772016813) (lf 15772016813)) (lf 16040714383) (lf 3211529)) (node (node (lf 927837190414786694) (lf 123154966773832) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1387172460931514421) (lf 1310752) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 53332555767837) (lf 3547567)) (node (node (lf 12416458905) (lf 9371783753541599313964) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 114362497499206) (lf 103916399665325) (lf 103916399665325)) (lf 876643) (lf 3375481)) (node (node (lf 720663361889681550) (lf 108860778528776) (lf 720663361889681550) (lf 720663361889681550)) (lf 1728707) (lf 16980549813) (lf 131954482839580))) (node (node (node (lf 4764852231) (lf 126456924258376) (lf 4764852231) (lf 4764852231)) (node (lf 103365905588364) (lf 114358739402766) (lf 103365905588364) (lf 103365905588364)) (lf 6107603027) (lf 3227925)) (node (node (lf 97317584773261) (lf 1135032460087623780) (lf 97317584773261) (lf 97317584773261)) (node (lf 104465954029718) (lf 8781641058972081029152) (lf 104465954029718) (lf 104465954029718)) (lf 1843297) (lf 3178833)) (node (node (lf 1286173) (lf 9298113871936450363438) (lf 1286173) (lf 1286173)) (lf 4362592315) (lf 13503584176538450182222) (lf 3408255)) (node (node (lf 10625756967207516225560) (lf 8781532959386884407304) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 98531217821735768159698950) (lf 16980599019) (lf 107212987891742))) (node (node (node (lf 9740205152083657170948) (lf 131956429316192) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458762415) (lf 7231844337501482516506) (lf 131404458762415) (lf 131404458762415)) (lf 1761367) (lf 3522851)) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 130855037943876) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3244381)) (node (node (lf 6241361933) (lf 1026937271326900308) (lf 6241361933) (lf 6241361933)) (lf 12819226783) (lf 16175194321) (lf 123158389719136)) (node (node (lf 123708011454617) (lf 6936669403027247153164) (lf 123708011454617) (lf 123708011454617)) (lf 647179) (lf 16980549821) (lf 878307491996762156)))) (node (node (node (node (lf 1106053) (lf 954870335466537012) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 96766418878476) (lf 26940786663433) (lf 26940786663433)) (lf 1695823) (lf 139654890127552)) (node (node (lf 918828891648401540) (lf 131951865495580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390276241) (lf 8781532969282489057306) (lf 97318390276241) (lf 97318390276241)) (lf 6107586587) (lf 3359035)) (node (node (lf 1253401) (lf 9297996775047603634216) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 130853695766576) (lf 35738221977629) (lf 35738221977629)) (lf 1071983720075411622) (lf 3309933)) (node (node (lf 18144022421519) (lf 6493947543058389352456) (lf 18144022421519) (lf 18144022421519)) (lf 12953559217) (lf 2007157) (lf 1135014318682636312))) (node (node (node (lf 4630618117) (lf 107215269199936) (lf 4630618117) (lf 4630618117)) (node (lf 128655344107682) (lf 7231817309306648477710) (lf 128655344107682) (lf 128655344107682)) (lf 184723389923400) (lf 3195149)) (node (node (lf 88520417992845) (lf 9664659528) (lf 88520417992845) (lf 88520417992845)) (node (lf 16376070325) (lf 96767761055776) (lf 16376070325) (lf 16376070325)) (lf 12839492374438441861148) (lf 3260741)) (node (node (lf 32437673631771) (lf 8412670155297269645356) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 120960238452816) (lf 139100906021021) (lf 139100906021021)) (lf 1958123) (lf 3473785)) (node (node (lf 855771350710796430) (lf 130851011411976) (lf 855771350710796430) (lf 855771350710796430)) (lf 11953868501719538221060) (lf 25233924212) (lf 878294296917508126))) (node (node (node (lf 13355786375) (lf 138551552344136) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994319) (lf 7305703364793423233038) (lf 34637904994319) (lf 34637904994319)) (lf 14698602707) (lf 3490073)) (node (node (lf 114909770817673) (lf 131951596470296) (lf 114909770817673) (lf 114909770817673)) (node (lf 8120639541) (lf 108863462883376) (lf 8120639541) (lf 8120639541)) (lf 15101305041) (lf 3342673)) (node (node (lf 1946378253) (lf 9297996781644673400884) (lf 1946378253) (lf 1946378253)) (lf 4228341791) (lf 13503584176538181550126) (lf 107212585435160)) (node (node (lf 106113677910173) (lf 114358336749576) (lf 106113677910173) (lf 106113677910173)) (lf 1035941177349128326) (lf 17114816731) (lf 878300894658461736))) (node (node (node (lf 684626317392527492) (lf 1035953271707844708) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452239) (lf 103364428267546) (lf 16040452239) (lf 16040452239)) (lf 118211661586583) (lf 3457325)) (node (node (lf 5704491033) (lf 9371720694350722990108) (lf 5704491033) (lf 5704491033)) (node (lf 11585104751533025091610) (lf 130855172161606) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 6778806341) (lf 3318163)) (node (node (lf 103914654638235) (lf 1135030259722158176) (lf 103914654638235) (lf 103914654638235)) (lf 35738356260913) (lf 132507191877809) (lf 13087408248)) (node (node (lf 8265006124671624773776) (lf 87970325725196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1679555) (lf 2089087) (lf 1008913530458210348)))) (node (node (node (node (lf 1204359) (lf 131954483036212) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145800) (lf 7305793435686459179020) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7449731143) (lf 3162371)) (node (node (lf 25840603750407) (lf 954857688666898476) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607889) (lf 120956614574106) (lf 132504104607889) (lf 132504104607889)) (lf 14832853147) (lf 3195197)) (node (node (lf 3825475609) (lf 9298167911833444024360) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 114361826410556) (lf 68723570810925) (lf 68723570810925)) (lf 16175112361) (lf 3285391)) (node (node (lf 10551816850933027127310) (lf 84671522357256) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12953526433) (lf 8121131061) (lf 878297595318222876))) (node (node (node (lf 13221601413) (lf 1026927930309902400) (lf 13221601413) (lf 13221601413)) (node (lf 4094042157) (lf 87970459942926) (lf 4094042157) (lf 4094042157)) (lf 132505178579089) (lf 3326221)) (node (node (lf 97316511015049) (lf 1026937272937513044) (lf 97316511015049) (lf 97316511015049)) (node (lf 516119) (lf 8781532972581023940640) (lf 516119) (lf 516119)) (lf 121510330736797) (lf 3227975)) (node (node (lf 102815008792731) (lf 1026915281094344748) (lf 102815008792731) (lf 102815008792731)) (lf 106115557073053) (lf 8389435437) (lf 3219847)) (node (node (lf 53328528793625) (lf 8117360100739585015816) (lf 53328528793625) (lf 53328528793625)) (lf 954875284410613892) (lf 8523849851) (lf 878304192522305566))) (node (node (node (lf 13355901063) (lf 116561319755860) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 8117414147233648443406) (lf 61027123585039) (lf 61027123585039)) (lf 12544308438262509879364) (lf 3277083)) (node (node (lf 7674566190327676371080) (lf 7822176177757792567324) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 107764756545596) (lf 3825541145) (lf 3825541145)) (lf 123709890896033) (lf 3424599)) (node (node (lf 51131384569883) (lf 131954280824896) (lf 51131384569883) (lf 51131384569883)) (lf 8523341855) (lf 140203773452463) (lf 107213927612460)) (node (node (lf 123705863954577) (lf 130851011411976) (lf 123705863954577) (lf 123705863954577)) (lf 40136939708425) (lf 2072701) (lf 963877533915988008))) (node (node (node (lf 756688309946753156) (lf 1144039662764933220) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 26941189365801) (lf 120956614574106) (lf 26941189365801) (lf 26941189365801)) (lf 15101255833) (lf 3244337)) (node (node (lf 10182981059645553180690) (lf 1080969474154692636) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819325083) (lf 1802332) (lf 12819325083) (lf 12819325083)) (lf 16443547845) (lf 3514795)) (node (node (lf 121508719730843) (lf 76974940848136) (lf 121508719730843) (lf 121508719730843)) (lf 11806208975238779568176) (lf 16174948529) (lf 878296495538143256)) (node (node (lf 159435763007523) (lf 8117288045344570212364) (lf 159435763007523) (lf 159435763007523)) (lf 1794255) (lf 17114816751) (lf 878300895061114926))))) (node (node (node (node (node (lf 155653) (lf 1026927929101942830) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 108861046964236) (lf 6912548903) (lf 6912548903)) (lf 1053962173398220994) (lf 17114734817)) (node (node (lf 1206980094170578948) (lf 138551552344184) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381430828) (lf 96767358402586) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14363033752) (lf 3391797)) (node (node (lf 5838675991) (lf 1026906485001322524) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 107763951239216) (lf 35738222026805) (lf 35738222026805)) (lf 1612349146650951718) (lf 3424615)) (node (node (lf 846764701413228684) (lf 6493893499862860808200) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115691421873) (lf 2056437) (lf 954870333587488792))) (node (node (node (lf 1597603) (lf 107214866546746) (lf 1597603) (lf 1597603)) (node (lf 12416524425) (lf 8117504218126684389388) (lf 12416524425) (lf 12416524425)) (lf 14027448463) (lf 3547567)) (node (node (lf 113811198828687) (lf 131953073455150) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497287824) (lf 108862389141536) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 68725987057755) (lf 3440961)) (node (node (lf 10268893321) (lf 8412553061706957799468) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187765) (lf 114362363281476) (lf 106115557187765) (lf 106115557187765)) (lf 16108011688) (lf 3473779)) (node (node (lf 87421577519247) (lf 96766150443016) (lf 87421577519247) (lf 87421577519247)) (lf 581699) (lf 7852564533) (lf 954870333855924252))) (node (node (node (lf 4764803079) (lf 116561319460936) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 103363622961166) (lf 11879686285) (lf 11879686285)) (lf 1080987069898670224) (lf 3293455)) (node (node (lf 88520417976457) (lf 131956428898400) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564839) (lf 114359947362336) (lf 1564839) (lf 1564839)) (lf 9298167940976811278492) (lf 3195211)) (node (node (lf 981886983952629915) (lf 8412553062806469427246) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401697964) (lf 200119438573612) (lf 3539325)) (node (node (lf 10625612834976808796184) (lf 103363220307976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 56630687899719) (lf 8523833403) (lf 1026927928028200990))) (node (node (node (lf 9740205143286557491204) (lf 1135024766928781398) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 120955809267726) (lf 97318524477583) (lf 97318524477583)) (lf 16443416773) (lf 3277089)) (node (node (lf 1204243) (lf 9297915703657241051164) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 114362363281476) (lf 12416622745) (lf 12416622745)) (lf 15101206689) (lf 3490139)) (node (node (lf 51129505521677) (lf 138546787582024) (lf 51129505521677) (lf 51129505521677)) (lf 12819325103) (lf 9372026984762097385646) (lf 13087408200)) (node (node (lf 123705863938193) (lf 8781289767206029213708) (lf 123705863938193) (lf 123705863938193)) (lf 647235) (lf 16980598973) (lf 878297596391964716)))) (node (node (node (node (lf 548871) (lf 878304193998700596) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 130851279847436) (lf 15503532199) (lf 15503532199)) (lf 14832738501) (lf 16980517057)) (node (node (lf 95118293082253) (lf 954848892573876252) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783057) (lf 7674728324857902694426) (lf 106114751783057) (lf 106114751783057)) (lf 6241869907) (lf 3424567)) (node (node (lf 14429659287) (lf 8412490009113151242280) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 8781541988576371720240) (lf 68723570860085) (lf 68723570860085)) (lf 16040911015) (lf 3178861)) (node (node (lf 990895282853224588) (lf 78074452492296) (lf 990895282853224588) (lf 990895282853224588)) (lf 12953575585) (lf 2056403) (lf 131951596429336))) (node (node (node (lf 73733) (lf 131954483085370) (lf 73733) (lf 73733)) (node (lf 102266259734690) (lf 84671925010446) (lf 102266259734690) (lf 102266259734690)) (lf 1712209) (lf 3227913)) (node (node (lf 927837191354318991) (lf 125353990062152) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12617973941) (lf 130852622024736) (lf 12617973941) (lf 12617973941)) (lf 68725987057693) (lf 3178821)) (node (node (lf 12416393353) (lf 131952938647596) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665309) (lf 120959567364166) (lf 103916399665309) (lf 103916399665309)) (lf 1007723) (lf 3408249)) (node (node (lf 855771900802187414) (lf 114358336749576) (lf 855771900802187414) (lf 855771900802187414)) (lf 1859779) (lf 16443547861) (lf 107212853674012))) (node (node (node (lf 9597689991) (lf 16106717195) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 120955809267726) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 3277077)) (node (node (lf 114909770817677) (lf 16107307128) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362543157) (lf 130852622024736) (lf 4362543157) (lf 4362543157)) (lf 53332555735073) (lf 3211601)) (node (node (lf 2214830107) (lf 9298167915131978907694) (lf 2214830107) (lf 2214830107)) (lf 4362592303) (lf 13503584176538450182190) (lf 3441023)) (node (node (lf 10625756967207516209176) (lf 108860778528776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 127008023109831) (lf 16980599003) (lf 1135014319085289502))) (node (node (node (lf 92918464454789) (lf 123158389522528) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403519221903) (lf 8117288053041151606810) (lf 131403519221903) (lf 131403519221903)) (lf 188022327492630) (lf 3375401)) (node (node (lf 14161240211) (lf 8264916049926136627228) (lf 14161240211) (lf 14161240211)) (node (lf 864792845361676440) (lf 114362497499206) (lf 864792845361676440) (lf 864792845361676440)) (lf 15772459235) (lf 3277149)) (node (node (lf 6241624093) (lf 9298185950421209350228) (lf 6241624093) (lf 6241624093)) (lf 17114325167) (lf 16175194289) (lf 125357412974692)) (node (node (lf 123708011454609) (lf 7231817308207136849932) (lf 123708011454609) (lf 123708011454609)) (lf 876635) (lf 16980353213) (lf 107213927022636)))) (node (node (node (node (lf 1204357) (lf 1008913530995081268) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 8781442889593360089100) (lf 31339370061833) (lf 31339370061833)) (lf 5436465223) (lf 139654889996480)) (node (node (lf 918828892453732493) (lf 1134992877669023772) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751766673) (lf 108861986488346) (lf 106114751766673) (lf 106114751766673)) (lf 12765696388745191374874) (lf 3391803)) (node (node (lf 2214797335) (lf 131952670212136) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311925) (lf 7305793462074738245692) (lf 68723839311925) (lf 68723839311925)) (lf 16175128805) (lf 3342701)) (node (node (lf 34636831121423) (lf 6936669400828223897608) (lf 34636831121423) (lf 34636831121423)) (lf 12953559201) (lf 8389599349) (lf 1144021517937393688))) (node (node (node (lf 565253) (lf 954870336271843392) (lf 565253) (lf 565253)) (node (lf 128655344124066) (lf 7305604285601620901902) (lf 128655344124066) (lf 128655344124066)) (lf 184724396580942) (lf 3244301)) (node (node (lf 97316511015053) (lf 138548129792072) (lf 97316511015053) (lf 97316511015053)) (node (lf 16376103093) (lf 8117414157129253093408) (lf 16376103093) (lf 16376103093)) (lf 12839492372788973043740) (lf 3342661)) (node (node (lf 85232590831888008332066826) (lf 9298113870836938735660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557138605) (lf 130855843250256) (lf 106115557138605) (lf 106115557138605)) (lf 1925347) (lf 3506553)) (node (node (lf 1318945) (lf 7231916385199915925512) (lf 1318945) (lf 1318945)) (lf 11953940559313576148996) (lf 206716307144760) (lf 878296495940796446))) (node (node (node (lf 10134610055) (lf 139651063988296) (lf 10134610055) (lf 10134610055)) (node (lf 61027123601455) (lf 8117360104038119899150) (lf 61027123601455) (lf 61027123601455)) (lf 8043744303020015894674) (lf 3162395)) (node (node (lf 114910844559497) (lf 1080980469002698776) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362543145) (lf 114361021104176) (lf 4362543145) (lf 4362543145)) (lf 1843421) (lf 3391829)) (node (node (lf 4093878299) (lf 131953475518516) (lf 4093878299) (lf 4093878299)) (lf 8523341883) (lf 140203907735783) (lf 107212853870620)) (node (node (lf 88521357598865) (lf 8781587002582412951560) (lf 88521357598865) (lf 88521357598865)) (lf 1035945575395639430) (lf 17114816699) (lf 878307491728326696))) (node (node (node (lf 756683911430455428) (lf 131956697751652) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 107762474844186) (lf 131403384938639) (lf 131403384938639)) (lf 118211594469526) (lf 3359023)) (node (node (lf 5704687641) (lf 8412499009715336232988) (lf 5704687641) (lf 5704687641)) (node (lf 12819341499) (lf 120960238452816) (lf 12819341499) (lf 12819341499)) (lf 7852564549) (lf 3375457)) (node (node (lf 121506840682651) (lf 1135032458745413732) (lf 121506840682651) (lf 121506840682651)) (lf 35738356260897) (lf 1974481) (lf 138551552508028)) (node (node (lf 8265006124671624741008) (lf 6936696424625011425292) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1794253) (lf 210015244730478) (lf 131954482970668)))) (node (node (node (node (lf 1335431) (lf 107214464286772) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 8117450174931155845132) (lf 11879653543) (lf 11879653543)) (lf 5302181903) (lf 3195139)) (node (node (lf 9961593097067773902854) (lf 1026915282704957484) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7084346957107568115856) (lf 8781641055673546145818) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14698569883) (lf 3309885)) (node (node (lf 3825410057) (lf 9298185926231953539112) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 130854501072956) (lf 68723570810909) (lf 68723570810909)) (lf 16108011748) (lf 3309935)) (node (node (lf 88521357615255) (lf 8781343808202534502408) (lf 88521357615255) (lf 88521357615255)) (lf 12953460897) (lf 8389566565) (lf 878300893853155356))) (node (node (node (lf 1105927) (lf 1035935129564659776) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 8117288046444081840142) (lf 3288702989) (lf 3288702989)) (lf 1080987069898670284) (lf 3162383)) (node (node (lf 114908697059465) (lf 131955623592020) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396149973103722518) (lf 7674737335355692335136) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 139103053717661) (lf 3342663)) (node (node (lf 120407194837147) (lf 9298185928430976794668) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 200119438622820) (lf 3375485)) (node (node (lf 53330676293663) (lf 96766150443016) (lf 53330676293663) (lf 53330676293663)) (lf 1026932878448541828) (lf 8389615723) (lf 878307491057238046))) (node (node (node (lf 13356032135) (lf 1135023667417153620) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 107761669537806) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14832804051) (lf 3326235)) (node (node (lf 7674638247921714299016) (lf 8264898035527627112476) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8120639529) (lf 108864268189756) (lf 8120639529) (lf 8120639529)) (lf 15101304993) (lf 3473751)) (node (node (lf 2214830093) (lf 131956428505160) (lf 2214830093) (lf 2214830093)) (lf 12953575611) (lf 9372026984762366017742) (lf 107214061830190)) (node (node (lf 88521223381137) (lf 78074720927756) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453641) (lf 8389615709) (lf 1026927928699289640))) (node (node (node (lf 106507) (lf 126456924405862) (lf 106507) (lf 106507)) (node (lf 35737416622125) (lf 1261594) (lf 35737416622125) (lf 35737416622125)) (lf 15101239449) (lf 3260721)) (node (node (lf 10182981059645553131524) (lf 131951864905756) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 16845889723) (lf 130856648556636) (lf 16845889723) (lf 16845889723)) (lf 134155788370116) (lf 3391845)) (node (node (lf 103914654638221) (lf 8117197971152999383048) (lf 103914654638221) (lf 103914654638221)) (lf 11806208975238779568160) (lf 1007733) (lf 878297595049787416)) (node (node (lf 1368227) (lf 87970325725196) (lf 1368227) (lf 1368227)) (lf 1925327) (lf 17114816703) (lf 878304193596047406))))) (node (node (node (node (node (lf 548869) (lf 1035935128356700206) (lf 548869) (lf 548869)) (node (lf 6912532515) (lf 114358605185036) (lf 6912532515) (lf 6912532515)) (lf 14027432133) (lf 17114734785)) (node (node (lf 1206988890263601156) (lf 139651063988344) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381414440) (lf 7231970438291049119770) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 15034138776) (lf 3424565)) (node (node (lf 2080563207) (lf 9298185919634883772444) (lf 2080563207) (lf 2080563207)) (node (lf 35738222026781) (lf 7674737344151785357360) (lf 35738222026781) (lf 35738222026781)) (lf 16040911075) (lf 3457383)) (node (node (lf 990879889489084556) (lf 6936615357632695353352) (lf 990879889489084556) (lf 990879889489084556)) (lf 12953575613) (lf 2007267) (lf 1008913529116033048))) (node (node (node (lf 873787397950718084) (lf 954870335869190202) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173576) (lf 114358605185036) (lf 828759099802173576) (lf 828759099802173576)) (lf 16040714439) (lf 3383707)) (node (node (lf 783713206245908614) (lf 1026922979286351930) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482805) (lf 114359947362336) (lf 1482805) (lf 1482805)) (lf 68725718605909) (lf 3506497)) (node (node (lf 101715631349897) (lf 837764096744439852) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187757) (lf 120959433146436) (lf 106115557187757) (lf 106115557187757)) (lf 16107995304) (lf 3506547)) (node (node (lf 105014032031887) (lf 103363220307976) (lf 105014032031887) (lf 105014032031887)) (lf 1614019) (lf 16980549861) (lf 1008913529384468508))) (node (node (node (lf 1543626759) (lf 117660831105096) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 107761669537806) (lf 12684992653) (lf 12684992653)) (lf 1080987069898653840) (lf 3326223)) (node (node (lf 97316510998665) (lf 1135030261064368224) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564823) (lf 8781587015776552484896) (lf 1564823) (lf 1564823)) (lf 9298154428528259072156) (lf 3293515)) (node (node (lf 981886983818403986) (lf 131953072865326) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401697948) (lf 1957999) (lf 3359103)) (node (node (lf 10625756950164884652056) (lf 8781496930589865377800) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 98530627489893313900199942) (lf 8255135803) (lf 1035935127282958366))) (node (node (node (lf 9740205152082650513412) (lf 1026943873429831776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 130851414065166) (lf 131403519221927) (lf 131403519221927)) (lf 134705007206597) (lf 3326241)) (node (node (lf 221203) (lf 6420241642551826022428) (lf 221203) (lf 221203)) (node (lf 12953526441) (lf 120959433146436) (lf 12953526441) (lf 12953526441)) (lf 6913040483) (lf 3178845)) (node (node (lf 51131384602653) (lf 8412724220483030745172) (lf 51131384602653) (lf 51131384602653)) (lf 12819325087) (lf 9372022478413690945710) (lf 116561319952468)) (node (node (lf 106113677861009) (lf 5903651734897633214476) (lf 106113677861009) (lf 106113677861009)) (lf 745551) (lf 139105067049149) (lf 878300894926897196)))) (node (node (node (node (lf 548883) (lf 878307492533633076) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 7305703363693911605260) (lf 15503581351) (lf 15503581351)) (lf 13758931085) (lf 16175079617)) (node (node (lf 774704907479523460) (lf 1008892088102420508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030849681) (lf 8117450182627737239578) (lf 132503030849681) (lf 132503030849681)) (lf 8255152219) (lf 3473719)) (node (node (lf 14429708439) (lf 7084360464600666636328) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860061) (lf 8117504237917893689392) (lf 68723570860061) (lf 68723570860061)) (lf 15503777959) (lf 3195245)) (node (node (lf 1302559) (lf 8781289765007005958152) (lf 1302559) (lf 1302559)) (lf 12953559225) (lf 1859795) (lf 131954482806808))) (node (node (node (lf 4630585349) (lf 107214866939962) (lf 4630585349) (lf 4630585349)) (node (lf 128654538801314) (lf 6493947546356924235790) (lf 128654538801314) (lf 128654538801314)) (lf 53331750412361) (lf 3326217)) (node (node (lf 927837191354310790) (lf 126453501706312) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134153036562613) (lf 7305703374689027883040) (lf 134153036562613) (lf 134153036562613)) (lf 68725718556701) (lf 3195205)) (node (node (lf 828750302635278472) (lf 1135001672419442732) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399599773) (lf 8781641079862801956934) (lf 103916399599773) (lf 103916399599773)) (lf 16040943843) (lf 3424633)) (node (node (lf 855771900802187406) (lf 120955406614536) (lf 855771900802187406) (lf 855771900802187406)) (lf 1613893) (lf 16443547829) (lf 1135014318951071772))) (node (node (node (lf 10134560903) (lf 16107724872) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 1163278) (lf 26941189316623) (lf 26941189316623)) (lf 14430150867) (lf 3326229)) (node (node (lf 114910844559501) (lf 138548129792120) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639465) (lf 103365904662576) (lf 3825639465) (lf 3825639465)) (lf 193520556802080) (lf 3244369)) (node (node (lf 18143888236557) (lf 9298185929530488422446) (lf 18143888236557) (lf 18143888236557)) (lf 4362592287) (lf 13503516619794991923246) (lf 3539327)) (node (node (lf 88521357631641) (lf 8781541966586139164680) (lf 88521357631641) (lf 88521357631641)) (lf 1035945575865442498) (lf 16980598971) (lf 1144021518340046878))) (node (node (node (lf 92919001391241) (lf 1135030264486920288) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 87971265249306) (lf 11745419407) (lf 11745419407)) (lf 14430134471) (lf 3424553)) (node (node (lf 5704458259) (lf 774704905868115996) (lf 5704458259) (lf 5704458259)) (node (lf 1531963) (lf 120959567364166) (lf 1531963) (lf 1531963)) (lf 8634112179769926238370) (lf 3293533)) (node (node (lf 51131384569869) (lf 1135023662652391508) (lf 51131384569869) (lf 51131384569869)) (lf 17114325151) (lf 16175194321) (lf 126456924602470)) (node (node (lf 8264866511433774596240) (lf 8117261023746805940236) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12175328519692063621130) (lf 139104664395965) (lf 954870334929666092)))) (node (node (node (node (lf 1335429) (lf 1026927929504596020) (lf 1335429) (lf 1335429)) (node (lf 1333096279248805926) (lf 7305757406889440149516) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 7449747535) (lf 139654084690112)) (node (node (lf 918828892453707908) (lf 837764098355052588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751733905) (lf 8781541976481743814682) (lf 106114751733905) (lf 106114751733905)) (lf 14832853203) (lf 3440955)) (node (node (lf 1677910025) (lf 8265096200508301541416) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311917) (lf 8117459208518689669180) (lf 68723839311917) (lf 68723839311917)) (lf 15504023721) (lf 3162479)) (node (node (lf 86440483642843358226989070) (lf 7231817306008113594376) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288670369) (lf 8121131109) (lf 878294296783290396))) (node (node (node (lf 9463472261) (lf 963877535526600768) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7674539167076483022862) (lf 1417261) (lf 1417261)) (lf 184724396580936) (lf 3260685)) (node (node (lf 114908697059469) (lf 139647641436232) (lf 114908697059469) (lf 114908697059469)) (node (lf 516153) (lf 8117450185926272122912) (lf 516153) (lf 516153)) (lf 12839492374438441811996) (lf 3162439)) (node (node (lf 85232590957989897477251082) (lf 1080987067414741036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557138589) (lf 130856648556636) (lf 106115557138589) (lf 106115557138589)) (lf 2056427) (lf 3539321)) (node (node (lf 35736342749213) (lf 7305703361494888349704) (lf 35736342749213) (lf 35736342749213)) (lf 11953940565910645915652) (lf 25233924152) (lf 878297595452440606))) (node (node (node (lf 11208351879) (lf 1008922877850550356) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 96766553096206) (lf 61026184060943) (lf 61026184060943)) (lf 1744981) (lf 3195163)) (node (node (lf 114910844690577) (lf 131951596863512) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362543129) (lf 120958090969136) (lf 4362543129) (lf 4362543129)) (lf 15101304993) (lf 3359063)) (node (node (lf 6241361947) (lf 131953878171706) (lf 6241361947) (lf 6241361947)) (lf 4228243487) (lf 132507192058031) (lf 107212988088350)) (node (node (lf 123705863954585) (lf 120955406614536) (lf 123705863954585) (lf 123705863954585)) (lf 8486466157489704943750) (lf 16846119099) (lf 107213658587176))) (node (node (node (lf 756688309476966532) (lf 125357412778084) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8781505959783715618958) (lf 108861986488346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101255893) (lf 3178801)) (node (node (lf 5704687645) (lf 1080959578549895196) (lf 5704687645) (lf 5704687645)) (node (lf 12685107355) (lf 1704016) (lf 12685107355) (lf 12685107355)) (lf 1603345245797105732) (lf 3440993)) (node (node (lf 103914386186381) (lf 1144039658134372452) (lf 103914386186381) (lf 103914386186381)) (lf 35738222010401) (lf 1974449) (lf 139651064135806)) (node (node (lf 8265006124671490523280) (lf 7231844329804901122060) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1925325) (lf 1720444884832075838) (lf 107213927415852)))) (node (node (node (node (lf 1597575) (lf 1135014320561684532) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 107761535320076) (lf 11342766217) (lf 11342766217)) (lf 7449731087) (lf 3227907)) (node (node (lf 9961593105863866925062) (lf 131952939237420) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8855301943827497320616) (lf 130852219371546) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846119067) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 1134999473396580392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570745373) (lf 8117459212916736180292) (lf 68723570745373) (lf 68723570745373)) (lf 131956832239784) (lf 3342703)) (node (node (lf 88521357615247) (lf 6493974564656153624584) (lf 88521357615247) (lf 88521357615247)) (lf 7121298999747529801888) (lf 8389566549) (lf 878304192388087836))) (node (node (node (lf 1006706695) (lf 131954483134528) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 87970459942926) (lf 4094009357) (lf 4094009357)) (lf 1008921229322190992) (lf 3211535)) (node (node (lf 97317584773263) (lf 1135023663994601556) (lf 97317584773263) (lf 97317584773263)) (node (lf 1564857) (lf 8117459193125526880288) (lf 1564857) (lf 1564857)) (lf 9298167940976811344076) (lf 3375433)) (node (node (lf 120409073901723) (lf 1135001672419835948) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 200118230614060) (lf 3391869)) (node (node (lf 35736342732825) (lf 8781442887394336833544) (lf 35736342732825) (lf 35736342732825)) (lf 1026937276495052932) (lf 8389615707) (lf 107212987498526))) (node (node (node (lf 1122313) (lf 1144030866671910996) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 108861181181966) (lf 12819243183) (lf 12819243183)) (lf 14295916741) (lf 3359007)) (node (node (lf 7674638256168252850316) (lf 8412471988117571960860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 1540156) (lf 8120639513) (lf 8120639513)) (lf 1843409) (lf 3490135)) (node (node (lf 4093911069) (lf 131956831207496) (lf 4093911069) (lf 4093911069)) (lf 12953575599) (lf 9372026984762366017710) (lf 107214464483380)) (node (node (lf 106113677893785) (lf 6493893502061884063756) (lf 106113677893785) (lf 106113677893785)) (lf 44535120437257) (lf 8389369917) (lf 131954482937896))) (node (node (node (lf 122891) (lf 1135033563021803622) (lf 122891) (lf 122891)) (node (lf 35737416622121) (lf 130852219371546) (lf 35737416622121) (lf 35737416622121)) (lf 15034138836) (lf 3309873)) (node (node (lf 10182981059645553180676) (lf 954848890963263516) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16845856923) (lf 1949806) (lf 16845856923) (lf 16845856923)) (lf 1892455) (lf 3457381)) (node (node (lf 121506840682637) (lf 76974940848136) (lf 121506840682637) (lf 121506840682637)) (lf 11806208975238779502624) (lf 1007715) (lf 878300893584719896)) (node (node (lf 1859747) (lf 96766418878476) (lf 1859747) (lf 1859747)) (lf 1794243) (lf 17114718399) (lf 107214061240366))))) (node (node (node (node (node (lf 90119) (lf 107214061633582) (lf 90119) (lf 90119)) (node (lf 6912598055) (lf 120955675049996) (lf 6912598055) (lf 6912598055)) (lf 14832771277) (lf 17114603713)) (node (node (lf 1206988891270258698) (lf 774704907478728732) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751783081) (lf 8117414153830718210074) (lf 106114751783081) (lf 106114751783081)) (lf 15034122392) (lf 3473717)) (node (node (lf 5838725143) (lf 1134992876326813724) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 8117459201921619902512) (lf 68723839311931) (lf 68723839311931)) (lf 15504007367) (lf 3506535)) (node (node (lf 990895282853224602) (lf 7231763262812585050120) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115691323553) (lf 2007251) (lf 1026927927625547800))) (node (node (node (lf 1089541) (lf 1008913531397734458) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 120955675049996) (lf 12550791341) (lf 12550791341)) (lf 13893165199) (lf 3178761)) (node (node (lf 927828394321764486) (lf 131954281414720) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094107701) (lf 120957017227296) (lf 4094107701) (lf 4094107701)) (lf 68725987057749) (lf 3522881)) (node (node (lf 10805780617) (lf 9297996777246626889772) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 130855037943876) (lf 106115557187741) (lf 106115557187741)) (lf 909419) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 107761266884616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1630403) (lf 16980549845) (lf 1026927927893983260))) (node (node (node (lf 2617368583) (lf 123158389325896) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 108861181181966) (lf 103915728511117) (lf 103915728511117)) (lf 5839167571) (lf 3195157)) (node (node (lf 114908697043081) (lf 125353990226020) (lf 114908697043081) (lf 114908697043081)) (node (lf 1368215) (lf 120957017227296) (lf 1368215) (lf 1368215)) (lf 9298167940976408625308) (lf 3342667)) (node (node (lf 981886983952621714) (lf 1135002771931070510) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808193998979228) (lf 69826438291503) (lf 3383707)) (node (node (lf 87046201075363972919820312) (lf 107761266884616) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 98531217785703672605851654) (lf 17114833147) (lf 131954482855966))) (node (node (node (lf 9740205152083657170950) (lf 1035951072684589152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 87971265249306) (lf 105015240155279) (lf 105015240155279)) (lf 1098999269653364932) (lf 3457315)) (node (node (lf 679955) (lf 6862963500321660567580) (lf 679955) (lf 679955)) (node (lf 12953526425) (lf 1605700) (lf 12953526425) (lf 12953526425)) (lf 6913024035) (lf 3195229)) (node (node (lf 4093878285) (lf 1080989269122383956) (lf 4093878285) (lf 4093878285)) (lf 17114325179) (lf 1974511) (lf 117660831580246)) (node (node (lf 123705863905425) (lf 84671790792716) (lf 123705863905425) (lf 123705863905425)) (lf 876623) (lf 16980549853) (lf 878304193461829676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214463893556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8117360102938608271372) (lf 1384489) (lf 1384489)) (lf 14832738445) (lf 139654890127584)) (node (node (lf 918820095555379332) (lf 1026906486611935260) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766697) (lf 107762474844186) (lf 106114751766697) (lf 106114751766697)) (lf 6241869851) (lf 3522871)) (node (node (lf 7895918115861830975622) (lf 8412553059507934543912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977645) (lf 120958090969136) (lf 35738221977645) (lf 35738221977645)) (lf 131407143297191) (lf 3260781)) (node (node (lf 18144022454287) (lf 84671522357256) (lf 18144022454287) (lf 18144022454287)) (lf 106115557105825) (lf 137455329886418) (lf 107212585238552))) (node (node (node (lf 106501) (lf 1135014320964337722) (lf 106501) (lf 106501)) (node (lf 128655344124076) (lf 6936669404126758780942) (lf 128655344124076) (lf 128655344124076)) (lf 1513262256791076936) (lf 3178765)) (node (node (lf 79724190736521) (lf 16107307080) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036562613) (lf 8117360113933724549152) (lf 134153036562613) (lf 134153036562613)) (lf 12839366271999406669852) (lf 3227973)) (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 130855172161606) (lf 139100906021037) (lf 139100906021037)) (lf 16846282987) (lf 3449251)) (node (node (lf 855771900802154638) (lf 1114120) (lf 855771900802154638) (lf 855771900802154638)) (lf 55531042054213) (lf 16443416757) (lf 1144021518205829148))) (node (node (node (lf 11208302727) (lf 13087211592) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 130851414065166) (lf 61026184060967) (lf 61026184060967)) (lf 14698586323) (lf 3424537)) (node (node (lf 97317584773257) (lf 1080956279746527256) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825639449) (lf 107763951239216) (lf 3825639449) (lf 3825639449)) (lf 1585320401323032608) (lf 3293521)) (node (node (lf 51129505521691) (lf 1135002771931463726) (lf 51129505521691) (lf 51129505521691)) (lf 8523358271) (lf 13503584176538449985582) (lf 107214463729675)) (node (node (lf 88521357631633) (lf 8117504215927661133832) (lf 88521357631633) (lf 88521357631633)) (lf 963883583311200390) (lf 17114816747) (lf 878296496611885096))) (node (node (node (lf 6198790635083801870468) (lf 1144037463741677664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226767) (lf 96767358402586) (lf 12819226767) (lf 12819226767)) (lf 14430036119) (lf 3457321)) (node (node (lf 3557007385) (lf 9297933718055750565916) (lf 3557007385) (lf 3557007385)) (node (lf 1414197357364871227) (lf 1622086) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1876069) (lf 3342685)) (node (node (lf 88521223397517) (lf 9298185957018279116896) (lf 88521223397517) (lf 88521223397517)) (lf 1581121) (lf 16175194289) (lf 16107724944)) (node (node (lf 8265006124671624773784) (lf 84671790792716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1695949) (lf 1139548161054572732) (lf 963877534184423468)))) (node (node (node (node (lf 1597573) (lf 1035935128759353396) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019272) (lf 8117414146134136815628) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 5436465167) (lf 138554573062336)) (node (node (lf 1171471) (lf 864785696119324716) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 114359544709146) (lf 132503030800529) (lf 132503030800529)) (lf 16846135515) (lf 3522875)) (node (node (lf 2214797321) (lf 9298113868637915480104) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311901) (lf 8781541995173441486908) (lf 68723839311901) (lf 68723839311901)) (lf 16175128745) (lf 3211631)) (node (node (lf 10551816850933027127318) (lf 7305604282303086018568) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12953526449) (lf 8121131093) (lf 878296495806578716))) (node (node (node (lf 13221568645) (lf 1008913531800387648) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 8781343811501069385742) (lf 33538393350157) (lf 33538393350157)) (lf 123709085556881) (lf 3293453)) (node (node (lf 88520417992841) (lf 1008922874427998292) (lf 88520417992841) (lf 88520417992841)) (node (lf 516135) (lf 107762877497376) (lf 516135) (lf 516135)) (lf 123709890928797) (lf 3211591)) (node (node (lf 85232590957988797898440714) (lf 9298167914032467279916) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139101174472885) (lf 7181475885) (lf 3187075)) (node (node (lf 53328528793629) (lf 7674638242969750470664) (lf 53328528793629) (lf 53328528793629)) (lf 1026937276964839618) (lf 2056315) (lf 878300893987373086))) (node (node (node (lf 13355835527) (lf 131955624009812) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 8781442890692871716878) (lf 61026049777679) (lf 61026049777679)) (lf 6241820741) (lf 3244315)) (node (node (lf 6493974569610265067656) (lf 6346436651858344083484) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120705081) (lf 1441840) (lf 8120705081) (lf 8120705081)) (lf 15101305041) (lf 3408215)) (node (node (lf 33537051025421) (lf 1026922977675739194) (lf 33537051025421) (lf 33537051025421)) (lf 8523341871) (lf 140203907735727) (lf 107213659177000)) (node (node (lf 106113677910161) (lf 8781641045777941495816) (lf 106113677910161) (lf 106113677910161)) (lf 44535120453701) (lf 9372081034554964132026) (lf 954870334661230632))) (node (node (node (lf 756688309946753158) (lf 1135032463510175844) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1450033) (lf 114359544709146) (lf 1450033) (lf 1450033)) (lf 14430150809) (lf 3211569)) (node (node (lf 10182981046451145162756) (lf 9297942725255005323292) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16845873339) (lf 130855843250256) (lf 16845873339) (lf 16845873339)) (lf 15369789637) (lf 3490145)) (node (node (lf 121506572230797) (lf 5903588682303826657288) (lf 121506572230797) (lf 121506572230797)) (lf 35738221944865) (lf 16174948529) (lf 878288798956634136)) (node (node (lf 1335331) (lf 7674566187574735667212) (lf 1335331) (lf 1335331)) (lf 1695939) (lf 210015244730430) (lf 1135014320024813612)))) (node (node (node (node (lf 1335443) (lf 1144021519816441908) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 108861046964236) (lf 12416589993) (lf 12416589993)) (lf 14027448519) (lf 3252619)) (node (node (lf 9961593105864873598986) (lf 94567664648236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8855234388183685070992) (lf 96767761055776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1810525) (lf 3375425)) (node (node (lf 88520954929289) (lf 9372080988917983051816) (lf 88520954929289) (lf 88520954929289)) (node (lf 95509714830349899919687708) (lf 108864805060676) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 131956832239784) (lf 3482023)) (node (node (lf 88521357582479) (lf 6936696422425988169736) (lf 88521357582479) (lf 88521357582479)) (lf 1597507) (lf 8389566517) (lf 878307490923020316))) (node (node (node (lf 1543577607) (lf 107215269593152) (lf 1543577607) (lf 1543577607)) (node (lf 1351112876781576204) (lf 8781370833098833657870) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 1080978823360118928) (lf 3244303)) (node (node (lf 114909770817679) (lf 1008923973939626070) (lf 114909770817679) (lf 114909770817679)) (node (lf 1515687) (lf 108862389141536) (lf 1515687) (lf 1515687)) (lf 8265136760400524181660) (lf 3457353)) (node (node (lf 837756402579759250) (lf 1144008871808794668) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 200119438622764) (lf 3416479)) (node (node (lf 53330676293661) (lf 7231970428395444469768) (lf 53330676293661) (lf 53330676293661)) (lf 8412670172895966150788) (lf 8389615675) (lf 954870333990141982))) (node (node (node (lf 40134926082057) (lf 1008923977362178134) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 8781541969884674048014) (lf 11879702671) (lf 11879702671)) (lf 14832804037) (lf 3440927)) (node (node (lf 7674638256168252850312) (lf 1080956280014962716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953526453) (lf 130854501072956) (lf 12953526453) (lf 12953526453)) (lf 15101206689) (lf 3539287)) (node (node (lf 6241394717) (lf 16107110472) (lf 6241394717) (lf 6241394717)) (lf 12953575583) (lf 8855513644349823500462) (lf 107214867136570)) (node (node (lf 123705863938201) (lf 8117206980551277395980) (lf 123705863938201) (lf 123705863938201)) (lf 1477220814650114056) (lf 14020088513050675216444) (lf 107213658980392))) (node (node (node (lf 221195) (lf 16107724920) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 7231916395095520575514) (lf 35737416605737) (lf 35737416605737)) (lf 123159665344664) (lf 3326257)) (node (node (lf 1237015) (lf 1080987066340999196) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 8781496952580097933360) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1612349146651181094) (lf 3359079)) (node (node (lf 121508719763613) (lf 5682236760618164142088) (lf 121508719763613) (lf 121508719763613)) (lf 11806208975238511067168) (lf 811091) (lf 878307490654584856)) (node (node (lf 1368103) (lf 103363488743436) (lf 1368103) (lf 1368103)) (lf 1925315) (lf 140204511707326) (lf 954870335063883822))))))
set_option maxRecDepth 524288 in
private def p20864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a5b0c41b00fa2d825e5c3a51795243616d890c87ab0e9c1ea43cd874e0f32229c3a908a50ee61d283b8967b168c59e43d3874e0f4a1e7c3a7079d13b61d584ec876f0e941db43bf874a0efa1dec3a507790eee1d283ba84e710a41394c35884630d25a5c3a51695320e22a84be990302f463fc057084e2daa63ec6ad0c5131ee2ba861498f313546074c23892e308a037c22100dd303e2058c0e98ef0fbc1fc84be98eb098c164471b8de21c6a639c4f709f2163a5f8c42917e131c6078806298d703242078c6a98b7033c62d409d809201f41d186290c7a1adc0318065013602741e2810306aa08046334c6f80fa18a431e8063013604440c681ec870f0e1c13482a298db13f428f4c6b8486024a630c07b18c131960618c6498d3149c2a74c6797de018c16c8ba697132e2410a4c65881e05f4631c035011d317e1eb803118be10c2630c02918c118b634e862c98c3317c62e4b8188162e0223fc469022211fa62fc6cb0c62020a62ec3db0861316e0938079844201de03b801100f1316629882610459315e2ee84b098ab010c5f7427380aa09cc05441a383460b22611c4950b1d2cce5998c2298a7088c164468f85761aa43474c1f8222121a32ac7390ca91b9e2998c1e8cc319843734c518a4a148c2748510976f0e942058037176d313e31486318e7218c24f7c4d708751c6608b806287c700cc1f283e308ae12cc1d886eb8dd61c64358415782ae289c0ac89ee82af055c0b68a98989b177429f4c4b89c6110a624c36505fd1f8e1388b4c8f9f1f3c3f4827d0fc51c3e1f383e50bba1c3a623c2710a6208b2622c3a5080a0ee2621c3770505310629a858e8e071cbc3814c3f8a6208ba33fc69d0cfd2cce20c8b32987b11342c7470f8e1e14fa390c7210b0130ee27785248e1b12bc60486ca8c8f1c3439c86ca80d31ce4323406780d200040334c398ad210ea324c7270c9130de39686f48ca7194c39b86aa8db31cbc36c4c338a6a30ca61ac04b0176029a619c5330b1d30c62b9843a985f012c05780a8980f09c46034c2d809600d405780728ccb1a74332452d8a5e14b42c74c2b8716185a614c1d70c25309e1d280370775309600d823298472ca4610c415165d307e0fe82328adb138c2b68442983b101c26c843c98370eac2c74c1782de305c04746998e721a6260cc2e70739305e1f98140982b004c0a24c13809602ec5aa46398d3a18e2608c41714b9303e22f84be9777052c1f4c3e907ca2eea606c5670bf21582331c7190cc5302e2988249045d302639c86e6980f14c42b04c058e061cbc3a5470f8e1e2dd42584c038a62100a600c04b015e029a5ffc16509611b5608386d497fb14c41194bfb881e02c40be808e97f300a40424bf787ce2f925fac56b0abd2fce0bf81f497e309ac0544bef805201925f6c2f502852fae1c98612976b05345eb80e51769196638c865897d300dc03a45e38bc617a42c74be780a20f425f2cbdf01092f862ee8be097c7159c30b4be1847a05b429f8b59010d1bb638886ec87170e2c1cc82c897bf2d6429f4bdd8a120f425edc20f0509155e30b85570c252f6613880a88cfb1bc433e4bb380622eca5ebc07b005e056c0414bd5833e06841644bd384062cda5e8c4cb08692f3e017808916b214f2388c6f10e212f362068094979700dc1de42af85c60aba5e4c2c1057a06c2363c6c707d92f1e35686ca978b18e434e86d08c571c9c3154ba585ca01d23a2cba50e892f0e31e8bc18e721c325dfc13105e12ef63a38744977703940994bb98e860212356c7390d592ede22f83b8976b04cc5ad862e9767020c1d887438c721a7435946a78d4e1aa43a146858e5e1a12348c7470d212ec60938070975f049c0f74bad88b6163a0d6c2d103592eae226847297530dac2af46d58b2e111c2d98ba50da92e9e10a8b6585762d9433546d38e7e1b4a534c15514d12e963a3872897470b6c5cd466f8e3e19ba5d0c6a30e5b1cbc3964b9f823a2e763108732973708645ccc5b3172f19bc38f8730972b0b7c1574b9385b616640d6c5b305521a0c39541a983520b140d649e582aa2792330c7390cc1188e31186a68c9f1cbc32747058db61a2638f87048d071cfc34146258c4a1a2415d466d8e5e19b237fc7470dfd2e462e3858e971f16b41584651824e01d2310c6210ca12e362e9858e970b13945c24b8b8b7e0bba5c4c6ff0e8e19aa5c3c7470da92e161e185008c971c64325490d85ae0b444864b838b4e17ba5c0c17d16ff00e40474397872e0e2416446af8e4e1aba5a5c03916950f461d383d096fb00e4206809096f7021414086310e7219da5bcc2610abd187e04286330c3e1abc1d94b778c6a2dd638c86ea96e709545b64b71884215a421f4b6f8bba1502042c07b01092db603e809c96d7097c0544b69803600545b3c22100e51ad639b86b496cb1d1c3444b63822e07125b0c04901392d7e210843e96bb18bc31dc7370c75047e08f82c896b71cdc3294b598e221bc431b4b57881202425aac423015111161fa83fb0879110e22183ef08892d4e253859d0bbd1bde37c86f6888f111c2354b5184160b225a7c3670ba60bfa5a6c42901592d2e20683ba96930d340dd837e968f15645a2c20d0a212d0e239810b090d2d061488b3f8116092259ec2cb061e0aa259dc21f04360b2259cc2cb06060de259bc4e509fd) (ReplayFast.packedGroup 6 0x1241e24d918bba12ca660c48f1981363e32d86ee8dd70ec437584ae9b1b2f142194bef805200f4630809b17de018c1aa810104f208043974d8b87ae34f26c4c3f507e60bd40a2801f0461361e01781690105361602183c49b072f1c1d84d818062020a6bfc2f5028935f62ca85b08b9704040dc811c8b9317242e584029af7074c05081ae9af30d5c2fa4d7780a21a726bac3a50816100a6b9c40f02fa12fa6b8c5c305e135be2ce84ad0bbd35b602b8427015135ae2dc85f49ad301441e7847900e12e765ce85b29acf0d3c1bd4d65869a0dea6b1c405184d0cfe19f82ae989304e46244d61869a357e16b85b31abb2e841bd4d5b882e10c46a08b6c9ab303240494d518c6618c43578d5107651ae635c871e9aaf0db42ff4d558bb212f26a9c6690e1614fa36cc7030db213fc2bf846a9aa3010c31486b700c601941e38b8985b22e22343c66f0d0d09ce2b582729a9f126425f4d4d8b662e841bc471980561c626a5cd49178a34f26a4c0291a8f058c0414d45899212f2217cd3b085d350e09481210591350632286d09a7f063c04d4d3d899610ba69dc62d0da134e60218cf3805233ca35cc6b90d9934de5ac80849a6b2f140424d33891e0fb2698c63b0ce9337e31d8d28992f14c466f468b992e1a2a17fc5cd05fd34b605982431a5934be31680649a5b097c04880a907ea34ae00d822c9a53012420d809a9a4f11bc1e74d25841e01da600cc0106d230ba691c255013d3486045822c9a2b00d468a4b73883a2dca663c2d10b6531f635886b30c9618b463e80f6918300cc02183d9118131f6004806291831c6463e88bf8066331a454c8a9117e0f0c4604d1f8c8a1bba68ec54d0e36190a313c02b007a1c6431486270caa18ec1f44d1b831e322268cc2430129345e01c840d1a2b031412180909a2700e42068d1188be0ee25b5c04b16d5314e10e8c529a1f04ac09182c898eb029c63a80a88c9b19343774d0d875e20e263ac36918e92dae05c8b6a9a17134c2434d0989a612f2679c15b19e5341e02980550591068e0d281a299e733cc0414b8984062e245e94641891e063c32081329a0b158428985649a07016c16443e9831e0fa404d4d0181ca03da67fccf50c7933f6024841b031e053467dc09b16ba020a67cc5270a7933de01e806299eb18c45eb4cf38c6618ac38c4cf1845a08c41048cef86c609d2676c743193133ae325863499d307f42764ce399c62d82673c04b17b310a45ec41ed89aa07b2672c7430765338e31e8631010933861e3824b09fa157a66dc3d919b5337e138823299bb127417e8144872b015c21380bd0e7e02a41318bd5072a04a40fa472787421c9a633c49b0b1d09ce05e8c6704d609cc0d0819f17aa2cec1ca82a299b70e8c393c16908ae1c9a638c6ad0c5631c41d84cd9879211a42424cd796ba2d82662c0371989335631e8631010d334e270861699a31384667c617199b18542e385fe999702a40e780ac8d130d9c2e985fe85771a2415d4ca5814e014c1644463883a3292092c45d08c6163a08fc125023d332631c8082998f115c1d84cc580a201c2661c4e1090d33060728155026517562ea8c48997f18ec04d46418cb2190404d4cbd8a12146a65dc5ab08cd32ce0648243196600540464cb989e22ed265bc5ab09f532d62c684fa9967090c62c4cb18a120f320fbc1f717f932be1dd83b908ba16ac27b858e995b092c5b6465788ee0f3a30ec22d045e07dc176861d0cae04da655cc7d076532a60938076994f03246534b7f881a2dfa653c24316f9329601e8b72994709841514ca189c21212371c6e30e011d362138057049602b234bc6970e99327e29f8c9d87d612c264dc0150459326622b83b4992f1c6c2a64c9396b6123c6498132992b05a40434c93801a19a2648c48f01ca04da647c4fd0be21522646c0290105322e21285090abd322601e809a990f08ec5fc4c8584762f72633c0bd04d610a40554c61807a2db262ec3fb045930c6213805717b11a9e35385de9843109c02b80ac981b18c45ee4c07824e12125eec02f01092f3e042800116d92ed60fc82ba976709545b04b398012026a599c52704aa153a3a3c0570d391cfe2138057014d1cf601e862f0c762db239cc3a30cd11cde12f80ac8e5f00a4633472780f62eca392c07f17691c8e03d8bce8c3f00c430f47218826318238fc41318b906b62cc81ac8e2b137461846fd8a5e30321d8c3a107610ed61d083b487670e841d943c987460f2209bc07f026d04d603f8134878f0e8c1e3413380fe04ca04fc07d013d026e03e809a878b0e8c1e246fb86922ce2041c07b0105021e03d8086811301ec04446a98d522cca37cc429180d1aa62098c208d3b10945ee461b8d52186a34bc6a90d2d199e39786668cb71a7432d464d8d3a1932322c69d0c890fb639c83ec801f1ce400744938df2124a36ec6f90db907e638f81f88de31c7c37e46718e3e19c235fc71f0d7d1b8e39f87208d1b1cfc34646e18e7e1cf2362c73f0df51a4e39f86928ce71d1c339465d8e8e197234dc6f10d351876393861c8d731c9c35c46698e6e19a230cc7370c311b0e39b87148b031c942c046c18e461602249c6e309251a36370849287db1b0c1f6468b8d8a0fb2334c6c107d90aee34682ba8ccf1a2c15d41f98cce07e230dc66903f1003e30d800e8c3b187400746198c32)) (q (ReplayFast.packedGroup 6 0x3ad620781771d67134c6db4eaf9d5e3ac61ee89ae9d5f109c6008a089d5b1d1c514417982f21302600c04b015e00d460045ed9b6e12fc2f68c229b6f130c6db84c09d57099c055835f054129ae0a8815b02d229aa754c16115653a9e1c7834680ab015463a4ab382d2059c5594ea5817a099c0d080a49d47123c4cc4653917e194c66049cd882a104c4e64ea1806234d669a84309d3f04441078066952f123c54b4e9d87ae10c274dc3d71b5d3a6626e843a98cf12746334e97803e04fa74acd8d010532965ea8ca49d2704341644e91868604e41a34e8f88462daa5e3c03107ae2f1c6d74e0f847a383a1f4c14b07d119060a78640992701fc6494bcf882e2f3a09bc151026d35862c98d6097c301ec5f04d2f883634ba733c59b1ccd2b3611d8acc9af70da46bd4c998066326272ec2d11cb9392e0588e4a9c170d3c72b44c78836131a6f5c0c71c15370626d8dc09ae30d4c6b84c9182aa32425cac335172933a601c8dea877f10341df45338a6633a26dec2e31b790cfe2d4833e9d1b10c45e3cbc707653a2e20f89ee9d130d7413a4e878a4e15326c0c26108fd2ea65d4855a99db00c46768d86990738246418d809d0b00dc5e5847700e92f3601c8bcc9d07010c6e44e818ce634f273fc41307b638126cac4071b2939f612082f304ba08aa2fac0bb0be9381e2038e069cf7062c4434e799a1e01d273bc23b178b38dc5e28e469763012c05b8bb096cf00dc5b34e75883e0f3a739c023045937b60638dec9ce300d412180c50119386e0a083f9014d31be01e8c6e98370ea460d4d01829634026cbc0430e31364e6048bc1095e0fac29e4b798a6215ac5bc4b5f8ae22d7a0b9c49902e631e26a7c037077134462058d108bab103c6a7413d827a1752697c3d91b2530d669786b297e315dc2214697809602e45f845f5809630d46cb8e1a8ac70d4c2e182ef0d2e17d22aec56307f61572737c16902ce2702736c5bf0bbd39ae2d782ae9cd30b6c2d94e6786320aa2732c2dd1b9939361a98e4c836304340d84e638d222e2a6a6c5991a99398602f82189cbf164c2d94e5d8b320aa272dc5a90559396608481a69caf16e42fb4cbf997e323272acbbd0bed394e2d985df1ca31b84395454f883a153a6afc5931abd393e2f584c29c9b170c2fb4667808a011c3334c9b8836326a5cac5af17291da63b480249c9706740b78c17011e00641f780a69b2f0da46cb4b57818e2d5a724c09f1a620a0a723c163010d391614082d30505390e0bb80949c8308dc0b680869bbb17b42c74bed893205e45f64d9589a2365201fc03f1bb938fe05f8d949c7b118c12a8e3b9a620a02049c245012538e612280949c6f132c2194b6382be2d8a71ac2e9044938ce2f0858e9c3f010c1ed8e1e9c63137c21e4e2f858e089270fce1f0e3d38b617182aa99eb33d4365454f8a9e2db2715c2f9045531761218c5c832301140c8809a8a9f190c38d854e9c53107c21e4e278456389600f81449c47044426481f29c43105c01e84311c3f34ec0324e1d87b61c7c69d8c549c37012c5aa4b57806a2d5a5f9c147003e08aa0cdc38f17e503a6074819b0281386617082aa9c2f09140bd808c9c2b2ddc0434e139b1a361a0ecc0ad03b202a2708c415164d383e2ee852717bd38361a8868e9beb080c696c4e50a012fd6214826b17e9338620a843288ff0bd411743c58c6618ac31786b500861064031847f07891d2e3a585f69937012431d86b519c22db262ec0b304be326c0488011002a31740544c9b84be0fbc1fa8c9b1a5935a601a80c7083e35a46fa4133891e053c0994e0b806a09145ab4c2f805a0f741d84c01985e30046cb4e0980620ec26e7c45f1b9d27be20389ee9c0f107c268843c9c0b010c1e34e0384760212641c14919052fde11d8bf69c03101c38a4dff9a8607ca6fec4dd088537ee2c284669bf313742b986169bef13742434df58812031c21e4cc9896233243774df381aa110a6f8c58d0b0a37c420284669be316342c284e90776119a6cdcd9b010d37be08384468be716e42f94ded8812318a681c0591a0537ae20683b89bd32f146d74d4f82ee353a6f3c06d05d204b26f2c41f08e50efe01c83be9bc700f420b842f885e018a6f0cb4308f9377e02183d900c53776020862497332e6410a4ddb851608b26ecc057084e0f3a658c4251961375e14a85249bab10542184dd389aa35ca6e8c41b1b25373e20583b69113222444583af111d37362cb85b28cb3103c0c08094826f03940178659026d372e2f386169b930f7401680629b8f00c40424dc5882e2db26e1c5670a4937060bf85eb09812e7631886cb086104765ce811c9b7f142429146598cb218d40444dbd8b5e0ac2566c23d159936ee61185e708c213026dcc5e70b5613023a4c6e10e9136de2308c228de72ef43794db5882e10c26d9cbc7086127fe11d823913fd331e2cc8cc69b6300c45dc83b09b5f104c2184dad807a01926d5c40107e6025400a82309b5301641e8461f8742187a6d3c63b16c130e62108c389b4b11546d04da38a4e10543344cbf807a32fc3174da18a7a13bc1de4d9f847614fa6cec035018601c26cdcb77095d362e6c583d70ce71b2c35688be84b7096c339866a898f01241e344c189820fcc26346278296189a6ccc409087d365e03880730412343a6cac42308792f7e5ef80889b27) (q (ReplayFast.packedGroup 6 0x2bd20d1c3610739056624c814681cf039c56b41198b4a13ea073c15903460f74018807b0742039c0d98119088e015c21383d109fa08ec70186370c5e18c4388871b0d961d1c771843313b2149c6d181130a7e15242de8253094617dc37984cc888f05640d183dd07ae039c4e58119816e049c03b820f024e02dc02580310476380c31b86310cfa1b2c140824b0152029420881a1086613241118d448227105474340e782b2068c0898aa90e8e039c20a8afc81cf00c470186310d9618dc388862f04760f7403d83a1086638dc7658da319f20ebc27980e6822736ac0d140e789e2149c70186370e22367c2de86330c9219f411d815b01ce03dc0e0811902260a0c1428253049e3b02073c0e701ca124a1f1c4ef1b8507662438e9f0a49068e0ac8447034626742c08159088e14dc0d1899d07c610c436586cf0d5a1c6c7048455084e015c5888d9709fa3a1c1258c211ada07646c443e387c610c436586cd0c621ab43158c8d1c122eec568499d8a8a1aac3a38ad08d571c845e38daf0d561b346928e088347068c22389ba8d670e2c2708de88d571aac35986b50c5a39fc62a8b891d0514de0ac81a3088e02040708a9f0b0205640d184470102038454f899d006210c475086cb0d9e08f4356871b076614dc29c8d6d0496109c02b8d9709fa141c1e788b30a9a11b42f18afe933b00c44ce83e308621b2c36686310d5a18ac0418e0917762f5c556499d80f627344ce89b502b6317a54fcc3113462a7c69c8ad09637104c6a8444782b200c470186310d96375457e81a302b200c470186310d9636bc2238b1a9c2f05fc2604de98c2e18542e385ff1aae0dac6104d258c562eea685c2df05912eee0788e828347068c56b44358342067c62941a38346049c05b804b02b200c411d8e030c6e18c433e86cb08621044054824b1a4a0a020d1cad71bd2109c02583cf08de0f440ac80310476380c6d8862f0c6211545ad86cb1baa10c421a8bf7099217642538747166a2b2c685850d05923afc610818d03462eec54e4de99bd22b5a67ac41519ea10c26f4c1590062380c31886cb1b5e2bba6e9cde90109363e22a8cc297f738cc2334beb9c36392a5e8c4e117d505660ac8af4915705c4200814282b322ac1d08a0902b20f741eb8bd117f600d44dd4bfb8162392c5d88bfb132226d44dc807f00ae109c3a38d6d07a23a8c4de8ee3049613f4293868a97a30f745e88ce7806a26ba617cee71b1e33025e8cc2f07ba02c41d08e4b17622fec7718bd0985f0f741eb8ce68ddb1bb42a14b1b8e8e272a0acc8ab1412056477043e3882a104c58541599db6056470d83a115fa29ec20a85271baa01fc36586c907da1ab445a8489185e2be422a8dd282b33b6c0588e171c963ba47758dd508622c6c54e85dd02b20f8a775c6731dd32fec57c4e1b8022004c058819d02de386a223c545088e1d1c5774edb9db6015c2a28aef088f010c01684130e3e1b2c36486cd0d5a1ad43158c2f088e0eca773c48f08ae05542574ee191563b845044ee58d5622fa771c41513b1339e0588ce704e235b44e54ee19daa26ba5e8ce17138627644cc89d5047201fc2478bd09dbf129c1d84edd847217742a14edb81622f6276cc5d908aa130276bc01117b13b5601a8bb099cf02c46734ed398a6047c03b4ed18bba05642584ecf8086111e01684469b2f109c1e84d8983a6121a223ce1f1b0a0f1c7418103088d0d1e1a382270689354e2f586169a8b08747498484915722ac57a46698a4e10643344c7d8a4e10641f64bd3805a045c45f845702be31f25e8c5dd1aa519ee331867a915722ac6c48bd11b2d160620a8b108927124c2c04bd195ae2aa46a28bd300ae3b3c6ea8bd10d3a2bea767c3a10d9630245e08af90996327c76584151d6e3b3653d8ec9982a2b725e9c9af1a8a3b2438f8bd115d914762b3851c888f111c3828bd29a8b26bc6a2871f1baa2bbc765c0570d3a2bf26a2c6c90d962f0435686cf0e361b3431586d10cca3b244d78c2f08aa0e8408b871900ce001c2138057081e1a741e884fd15fa10542938da30a9a1224125827904fa308429f818d0bb235140e44ec9935e1b3431581171d062bba45ac07f11690c8617683209d8f08e42ee8ec58a4e14fa64fc2390bba059464f40ed81da1862761c71f008630026cbc9f1115636244bc8ec314163754366862b1d8a109c6cb8a029d8b362445589791d86282c6ea86cd0c5603847628ec6912f0ddc44b4ec794163754367871b0d9a18ac20a85270152092c2a684fd1b2e0f445014ec3915636244bc80e1085209c46b680a9140600ec7614ec580761c62761c71f18031b34315871891572bd46c488ab141122d62478da2915b0c4c0d648ab806a02bc025807102462b5c6168035015e012c600841107de0244629823511550aae170833b055522ae1078431115e1b3c28c85170cfa22ac45888ad050235f4272824b040e1ca405286ff06da13fc2a388b49a1704ac6854ec18c4a19ac10b4c438472310a3a6c18d0e993afe1b5835d0c25313611c8c4c9d7b123c75e46618396198425a4d538a4e354a0fbc2ed03ed3af60a784ae9d6b3ad426985e10bce2eb42ea4e43881e390a6c4cd8915e93aee10e8eb98a16148a75bc07f091e38dc757cda30d9136266c48dab87ae2bba6c4ceaf15e9305612282f502ea36246d58c150129) (ReplayFast.packedGroup 6 0x2c9a14fc0370be9098e62e8c5b0172012c5b381c7143a012c05c822100ee01cc00983890aea012c05c812b024631d41fc8d891a1e098c052829f054606ac19c832502890e262938575038e02e40258b671c36088403b812b024631d41fd8d891a1e098c05283890a4a13bc391815b1565386e11e8ad89bbb00bc5004db98c8e33e26dac575199d071e62e81c7141136be0c581409b1f132c4fd4d89809602e413380a506be0a8a543c151150d349612f8d2498ff04240d541c780de3a3c0e345e58bca37720e3c25f0172071c0258b6901520fec120822c838f02e463f825f038e02e462d83ad009602a405283fb0aea0e22561cd8d01090e26110807702462da415183890466134c29281ab027236e427441c78172316c025869704be02a405283fb0aea36240c6822100ee04445b48031075a0a7c151823506de08cc292868909de087c30784c9011218dc31a87110cc6071c56183d719f22b026c4cd8f15663aa40b183d7162936060a381889aa7059c0a88992967300f438c46b188b6114a329c25d1c5504ce0c78b390265192e45f86b116ea192c22b865301ca3b9c0c68e2301ed35160288e7499eb1344638c0d3088531b617a8e2698b315dc7454bd3883e10ea5e3c41514c92dae2778c6c955707ec119470589de2bfa30fc18f026509a62638dd11a522d841038b370e0a37ba132c2c904ca0a8c04fc3610ac101be037861f09de027c555426584ca09a2037caab044208d403780b904be38ca037c21b00de08f45558b6b17a62c625b5c23d15422f1c6c4406f955601bc30f84ef013f08845a6406f9556027c02580b9046a086c5b5825f07f6029423f822d045e005417981ab021201ba5f6c5791bf90a6e12e83830535027e555809f17a7034c2bb88ae96370e446a9426984d20b2204fc09f15562c6c57a8bc782b62f1a58dca4917ae18c43658dd51635027e11a821b154a28e43938bc7154e05240a88a6709322fb417a818d028a007c115824b013d2f1e01880830c621b2c6da4b558ad6098414f4b1b9492293c6d78d77148d2aae09a89ae88e3107c1e8441185ea11fc11584011c49076659d8524826b04d42088031010a18cc3158db108aa187c27781d8882304d411a84110846030412f8b55003608b41fa8577087d10462bb841108e200f4679447199e62f4c0218a4b1d16291a208c235043615dc2088a390182108c12f829f1d5602a40298b3a8823086c2bb827700621c9c553840709a227bc61c841107f22aac6a28471178d04d609a8af48d57097c6104135935e04d401889cd04ee021458d86ab15dd2d362ba85248d5700c409a8e1b139a3b2a09ace1b04be08f470d82771d0631c467a86ab15e22b6c11a853118b23604117801b14ea0bb45a6814d031a3234317863116b61b2c09a83e5086131c611e8235043609dc5518aa118e22c6c5558c8d0a6236040a88a6698e3010c0188dd50e421b2c63886cc9d072de47258cf515f9392e10d8aa8854315d41c882a09c6715d414f4cff8836012467f8b6c9c37020410d80d90aea22ba10dc21b1c3615d427082730736185430b85c7017a333c3448d571d4a02ac00d83fb0465386e12f821a97330b6c5cc4e1782261c6c3678dd49933083c70e4c95858614423a1cc950e863262666cccd0a85383e1208c589c13006c00a80709be701441e94de98a0e14ca6d5c4d9080e130a6c7c167163128d60a88a349b1308f45214d8380f635467578dd497df18ac5f74d458c5218f45f74d3789aa385a04fc4171b6a350404f4d2584820a6a238c41d007a18bc319863b0c56026c5b6847100c533360188d36994707d408481f0990713bc676421b98b6086a633c21f0c2d086e10d89ae98bf350c6504c4198ce051a615c5d90c2d1b8e2e086e2983f360c218472f882e34d2296c16d1c1d086e271821b07ba2bd21eac44d08cd087e27485a50a49086e10d84e30aea0e6c526821f07aa1c9c579451d8222363a10fc03d00622fe46d8863308aa18ac03184e1183d086e27185750736136c10d823d043e0f7428e421f843608f426d84e30aea0e6c10f851d07ab08d401883d504960a741078e208a3b354c58c43d5807a356a10fc21b047a136c2ba839b1aa6290a10dc4db0aea0e6c6e584e300620eb404286330c560f541ee8a49007a14745f1861509d217f4107821b043e01840888487194212ec74981ee8a3b00f401880850c6618ac26d85750736372c1d686150c2e171c274820f00c2044424384bb1aae07ba274c5250a4613a427d43d5806202146d883d50c6618ac018803d00c6115426d8c1e88e304041aa82570e5d0f5630f84ef00620214319862b09b615d41cd8dcb09c609dc6208c2b0a8a292458d8a47084a142428e820f051201942af855d007614b42fe83d508e22cea58dc0311635315630a86170bff171c1b585fe988300c404286330c5615d41cd8c2b1946083c2238c31948e2de6212850916f130ae01880850c621b2c2718a491baa293a5e3c6ad1905138e2ba84e31be52eb62308bac89af101c26b8c389777015c1e74b898ae637f257fc5730a492ab61b781ca83b315cc26e81d8953f08cc3738c40939b105469a499d9aee2baa0bcc5eb02f11bce2f886128b03138430a4537872605c40f744938716333461541f9840a07e2223c3d918a903b6076806284a711cc24140e781ce)))) (q (q (ReplayFast.packedGroup 6 0x5ac58c4915922a12b448c415782ae27a40b48a8693d3055c4f448b784022e62106c35d041a342a09fc13f034d060e5e5812c82b3062c0ac8182911b12b425588b68d2f1a5c2c98b970b61222e462888d094e222a462c893117a12a44624efd8a4e2f82475c8eb11de129c4744efb87a211ca71dc209014238ea717c2e91bce01b47174ef9824e01446ce4ef788461c5277ac4090e2933960168ce517f11e2620b818f013618ec36487889de7098461f4ef1841209d2325c1550c953bbe13380869ddb314c03a4eeb8b06162427d4da385860af411247239b461c8a750c6910b8536e66dc8ce083db049c0f64e5b80ee01cc687c04f1a1d12761fa8ea08937127424d8c729717080413c821487030b8472d437d86a22e2a15ac381056a0df2774c1eb07393b9e17e8a9e9dcb014401b8cc500e611dc28a8df29dc3014403a443f881210fa1cbc30b072d0a6e120829a9667107459940b3816a02ca4e8c0c313a132b62048cac8b870d4c2e146b189361ac20fcc4e703f1397e16d8e5e9af704246bd409d8836027230ec07f0c393b6e26e8e289d87067405e873e96cf033c5b34ec1824a330a134c63b0d6a09a2757c0cd171119a61d186689b43366c31b84550e223682755c41713993aa62ba852509de33e232bcc2717960fbc32b41338d9604cc3644d939c6e364c36540b38166039a217c4cb0056045c2174d3b886234ec67b4ea18a5e32ba74fc0291d3d326e64d8ee49d3f0f6c6e9413d885204f2217c41307b610ba5e1ccf917862eca21fc0c7087d367e2938d9e8a83309c01b84ef0772150422a878a99af095466b4705841e1c1266ccd0f19b12f6e30b8aff06de2f6a749c4210e29107e20f87149c6310147184e8f880e30e209ecbd90a6209c400d801d080602ac09e8bfc9d07101c26c8e3e9a4710746914cf58aee33d2740c4730909312e06885731895192e019864a9cff0c9c1184e75859a1a1a1b4c35d06d207ca71dc36904e938ce11d8ace9c5738ec5b64e2781763652712c24517992e060588b80877f13bc1df4d9798ba039a076c02b01d9362e12a82829b0713f429941338caa18ec0994d3180a20f4428a8072812706040494cdf82f6024a176c2ed1921327e2658e370d9630245e08c9e995b03345af43c588aa0f1264ec18f1a51323e04386370c6a1c445ba8c9d0a811a1e1548687042d27a650b815513d1318e31d8cac977702a41b480a68b87170c1774b5984863562598c4d31c9d1ae635c8e7e9653015c6cb4b1d87ba37546a08462963711cc6504b13824e330a512c0b901cd286601f869e93a310340b78c6293531b2c36486310c762f3a375c4cb00663a0422b83e50dd523562098d8a91a70f6c76148cf9a62310a3c5c3eb09651e2620b8e368e9b105c0c78c890c761b2471b47238d92338209fc1af027d1b0666f862e8d57361c31a86630d562d8a1cbc59f1cd90e2615a82ee851b04bc0c2426796b233e2003c0070016368a0e4c3dd00dd07160b28388838708f42a041a583861cfa09ac1a50e3204d41338a1f017210542a289cd1c4a2caa0d2c1a504ce04d405c897d082a151405c89cd1c4a27520e1c28d1841069609a82670386045c02b8427082a149c5dd83d109fa1c8c67081c50d9e1b440af814b0e3619940898549049630840c681c906de109c5dd810d0be2015c1e885450d8227b40d28b3b072d1c8e3608722838b338436786d10cca1c6c0e2874d02251c8e2658a268d830eb424f86c11b9e117c26484790a2614544698ce111aa1e243c588cf0d92165c6d182db0b66112439586d308b11b06283846d0e45099e05c826713a11afe35f86c084cf099c51247378b5a163a1cbc57500ae109c1e885070a1a2eec237846d135211e41cb46ab831a1aaa133c2670e322ca2133cbd70c6a198c0ad802b022e04d402b84270e6e109c5dd846d00ae0f44283854509921c8c598852d16320e442ba82668e470e942058dcf08be13e439149a98592149430882eb09f2178c1594397872e099e667861504ce0db461047239846163c2e484bc826b2bd438c8135017226a439180b912f91c8e02b8427082a149c5eb86370c622eec1e8871b0d9613f4286843302261524264824b0be23084086839718f504d657a84150a4e1c646c1813514322f5c0ad89cd0c6e18c458e87110e361b2c21984c90aea2c6c589823d0e4614fc27785d9191d04d605c83dd026a280a6c1cd83143a070e08b8057084e10542938bd702b618dc31a86310e36198c365843309920f4427e81130a92092c2f88c21031a070c1b78c7a9b0700b41ee841508621b2c35686cd0c56045c033820f17620eca39bc1c5031a1cda358c46d0d6135562ee8ec50e221b3c38f48b5916a1b22636c3d700dd2a8622a8ce88e33317438c46b181d61ac2533cc231aa927362658e128e332bd405c89af07b6010c4e6871913e1273669c83db0746273411a8d83047a1c842448aa10292054412f8c6d14cd273601489cc8457097c12082f50455389622f84d30aea121c23e810b025a0af41738cce9c470fd429a8015195d386e2f186169b1318dc3888cf909de373a69cc3db1a711c6638c8d3b1ba9323e3078c8f0a3531d61ec8d389877090423f4bb18aea30ea34bc2db042917d60b583898bba12d2131c0371761071e62e8a288173071c05c804b16cd071e13181c70d2e) (q (ReplayFast.packedGroup 6 0x31cc6e743b78816125424b8c73076e119415841ef82a207bc1ee8a8e872b13f459442b187f21004611850709da006c1e841ef82b6054453684d503de0544017815b14da0ac40a48395047629fc4448a2c872b10ac02e80810562036c042863111ba28aa158c42b01ce2a3a0f7c15b02a229b40a482410bd63a9c0f7806f14e507be1c783dd07b62a2426a8d3708c20e546de82b1179207ba1cbc4a7072d2446084836d16a1243e1748484921739fc04a490586b60d74119490387d614ea480c41307b634f247ec175048e2f32479c40f012923be1038547166d23b60858efa91d70d7c0d748e9840209f410a48e78696357a471c405076d237620b8c6e870f08841218b54819f15ac11080cf070e047a46dc23b19f21c2c389863b0c722dcc0008e0291b3105c1ee8db286a316fc1a8470d85ca082411242f78e1a10ca0fec22d045e07f417b812491af2eec0d548cd805a32ac6d6450f80b6143c1e848c981ae2e22463c0c708122dc2462c4051d2522f62c98e52836b06d46b246a7837e12ac3538d6691730b5c0df8d5d1b990aa62cf8313055122de0e0837a916704e405081a885ff0cc417f43bf88aa0efa08fc11f009e0134769411f80e201cc10e811e914b105c20a89e291430f6470246c78a4e1074363489f81a62d7a44dc455179522660bf8c78912b05ec5e6473d8e7a2fe2251c4a30cd10f1601483d9078a36c2133c26717f11d2e12a841d1c55111e5ee8c4f088d199e01583dd1c41001e38586c30e2619fc31d825516662dcc1418e45069e001c33385c10e95224e31d825516662dcc1418e450b720d3c333874a8d8b139438086c509e9223e351872d0b69223625585de911705ec5bf452f882e38aa1ddc69d002232c41fa852f07720eec2268c7291130f74016803d082e10c46ad89171c421b2410082d90c762e2c04d866b0c4b0d5408086248e930f7448b46d387ea14d4657459d82b63bba2b1c3a5075613ea254c03117720ed222cc3a9074a0fc4261846685c7175c60d418385c62e3c0c14389874a13ea1c1ce5111dd0cde2a38562866b165c2d8432394d60c8c4f6814b13f1085e4f581551435060e6de8182841b057c53441e9817628920c1ce2d066a0ccc10682e3123204b410b888d03d2289c1068e2d066a0ccc19b838905c62464106812d1c5a0cd41998217030607a419b88eb070623244b78892870714e43068967095a2402191c15f13c9085e01a808c841b0b8c0f2812d00ba060c6f3888d1c5a0ccc19a8323066e0c042908525041a0a64302860d0706085c22c88c511b214e42548595116e24da254c971095225b222cc4590e921b4c4b4895712ea167447646d38b261b4c48785b11ca239b2369c59305b616cc39586e10da623bc4a1474992d625cc48d894d0b2e1b4a22cc53908b2258c48e894f12da09e41d78b0088b3165422c8911123e16c4750872888b3165416d88b70b66252422c8946842f1d244748539042e238a3a4c8dd1206241447985930da7080413c8ba2870714943028333066a0c8c19b830111b60ac42c888e707061b4c492893d127e16fc47783530e911b4e2ca85b10e561b842ca86d3126623bc49046d38e521a442ca86d3125a249c4a083af1ae2052c55a46d38e561b844778d6f0b7224a21c1c93b1262248c49c890b0b3a12b42df82db1ca507a64468e2d06660cd4191833706020b8c0f481e50706379c09681830a4a0a64369488782d2056c55a46d386de149430288d702d202040ad8ab5155e15fc5ee8569017618dc5648a3b0cfa362a2bfc0e1144a03721c1c57f03d20794171818305c638b408882a504760e0c0178acf08ae23f22bfc1e903ca22346f380810a4a0a6448a8ad487070e0c14c8b9683d338b419b8335066607a41c48169112614e444743899142221c256889883d30e240f4888d1c5a0cd42bf888f02b62a9a2bfce2d06020cdc1918333112a15fc29c88cc8aff38b4180833706460ccc44a85951afa15fc22c8539116515fe29c88bc88b30ebc22c43899c5a0ccc19a8323066e0c041c488db11290e267168335066e222c716888d071208ec171857f0722226a2bfc183071e2b5222cc7310e561bc436984f50afe11621c4ce2d066a0c8c19b83011112232429c88c7117222942c985bf11de1d0439d872d0d220e246e6489b84762c0244ac89b1142227c44a859b0e821cb42d84937929612a44a4492f80ba04b248cc3931c59245e20b8d3a91d70cd419b888a91b723ac46d8bbf126d236e25684ab125d236648b88db0956129c46c4917922e246425488e2922b08ec50348db922a236a5dfc4a9126522564508895113e164c7364b97972e1492464c8bd11920ebc4594659806a1962446c4d311192e5e5a8851a911b38b419a83371b7a13023a4c7490bed222e446888a950f2b1c513814d153125be0af89f491fb05a46c38ceb01f90d461a88bbe91e30d6472b48ef861a39b23d0c5b1186e1332012c7a1004923b6750873b1cd923a62ca85a111f9239e47888e712de23b246bc8ef11d223c447388ed11ae167475087291cd11d163a285b0920f0b6c5c548b784f222da47bc729177a395a472c9651af9085e10b8903120e14e447642178b620b6c398866f042e080447988f70a7223924b7c5b112cb1d1472648c5918a12a4255896a918b2594256896e911b052444688c493d3) (ReplayFast.packedGroup 6 0x158a170c2e10edd082e1d583a704151dae16e85b285ab0b7416a883e8b3f167c2c9881a8a8f151c6bc476384123a221a9c83f09ea20b2170c2e106a618143ba435385c21dcc2b3835306b6146428b89910b721d8c778876d0ed61d6c4778547180a35e23b1c77305c20d4c1ad82e50ae626441f88017003a0fdc05480e70412089c0488763194a0e723b1c60d07fa0fc41c9893f064e0bd43f88797098612ac543435385c21464302877506a6220c43b88e5105d0d4e28c82e10c0a1dd42dc87710ed61d7c1a9896f1af90b864c883f1002e15cc2b382e101221d64378c3ff074a008c49d80e719e113d62df8349060e0bba24ac7710ebe0b5c2d98349060e1252272c2d706fe1a8c39685b30b26165443b41ef87520e9c0f742e18ec21dcc4c882e10ee10ca61d283a715a62b441eb8ace85c325d428c851707fe005c00e82d7115a16cc39886f10eda1dac3ae84e505c213d43b185af1b7a0ab40388329044a082455549e390ee20e443a88ad1029237646e87f292ff0eac1d382b70402080c4bf875b0eda1dd45a285451ad5265e02e8ba2932315d43b7497f87560e9c10082030eb62d1c3b6497587560e942c8859b0b2613ec43a48eb821223aa4b9c59312e339a42dc835912df3954394496d86260c1c405496b86920c1c1bc49698fa20c4c3e942e386c20b8a488c02d1bbd23a61748910825305fc094409986aa0262459c1cf11650d4616988e88127103c049430d861a0d42144c2891c75143e212850e8dd7057c3754135836604d24b3c3a318f9254607380de8ec71dac3b183af0ec925364a88854900b08041018804896f0e941d484b71299055e0ab879692c7127c23342e387fe0ff41ad82e290f3216c1d7887690bb214c43c83af10b9200e40183af0ffd1efe3e183af0f7d255e42485170fa907561b681d518fd25461d7886490e721cc1d78856929f0e941d4894d8b5e119a3c1c81301ea2152078c0f1102203bc3c1494b90ae03d440c4949846609145a7494787fa00846bf49438f6e03d43df435d8682008c494409f87fe0fdc1ae809e9283005c00e807303ca01d249fc3a5127524f61ff8e72927738cc500493982ae1d4a46ec8730a72220210bc8dd042d24de2d384668aab0eac1d38555168924ce05481d7015924c61ad82328b8f171c60d42a985960aa204ec02907b62fe4318809c925b0ff401081cd1b01082e105851092530cc411848d9901a0c2c41047e79a1a20ca2c2c3ff0b090c2618487e7063220ba184c30906161fda10dc4cb043519ae1f880171c71189601688d907620ecc20b871f0d921b3435a862b1d9d0856312866b04290bae6a182ea924f049c6ce492596ba118a491c79f10420c34420492180a20f3a1b5c36706d608ca2c2c023046113b62c2815d09d9114e008801308da114c1fc83ce8af715ec2fb46ed99d22d2c22a84ef0dda12ca48fc23b0e9609540008b7a911b164c2dc888c923b0af415f80a104ea15142f9491b86be07441ce477d86ba0a2c386c1e518311a1e18b831112a117b60038ec48b0b2acc276816b13f1154e2e685ee8573164c6af85b305722e7a276c4ed02b6057c50b44ed956627ca26cc2870e191256731872887030b5c2da433d89762e0a17fc13906ca0bfa199c33d07010a3e172828f07390a360d9828c841b0d2c1bc41b785be0ccc1ce4195840608620a5cb9d010d041668380ac81330264082819481e303d4078877c826304c40db8a6c81670c8c059820d156a052c54644658b461a1a222c01f17f910d61038624878b040470642b18e52331a11bc95912c20c1c4aa421b882e04cc21941f5846e2b720f8c46304aa107468e41b1806e31120b3c0311c0505461c98cd281a3105c561405582a20154068898e8253136c72740d181a2056c0a88c5b14d9034646e80d102b605445368167029204a407381b083db0fbc1fc8b308363135456e85eb0726049c6508baf0c260db40d84129825223740ad815114da00bc0b3814909b6380c317863b024e2edc6508cc3150a11342f58393175e07b40f7c10d08e507b60938baf03ea063405b8a311a462a44212861717ce154c309419b9b1a380a094c15114dd035621a8ca881a305440b48a7900aa056c0a88a6d005e052426c840701aa03446a985e5025202fc701897f0c6e1c6c0cd8e8f1335066e293825511b610742a684ef1b0504a620384d91c52265c71f8c1d12fe10847018cd71335034606884d9024e07b471381f506be06c424240d5880e056c0a88a6d09b201540b3814901aa034456e81270bca01dc70484450886145c28c84ec81ab264406a821b0336265202ac15b02a229b40178167029223742f6805502523a0c5174129880e136474185e5025228b406a821b1462066e63c83f91c6104a62c485850b1a380c31b87110476101c26c8465187228c451b8d9f078a33e42ec8a3309de0ac46d540558bda23740f7815b02a229b40b38149146a2c6426a8495017a0e3c10d819b03e2328c545812918f22f541fc8054892b039c24a45ed83de054448d8a76892b125454545e59b6e17b422d85e4923705240a8802f02b629b446e849514e6246c10d8a6e9237101c26c803d1c0618bc31d8c3916e629f248cce0316ba2dca0f7c1ef11bb05440b48a9883df059c0f78adc892b31e424a849708c907be0ad815114da07bc22f8dc088cb))) (q (ReplayFast.packedGroup 6 0x6bc084848489cb0b5c30087cb12d61ee42b38688892b07bc23b8776856b0ea41d38de0843317343df4195804a065443582d704320b6c42a85970b661cd431182b486ff16942e342b5856a0dfc300834b069221b44008827062a089c3f842db90d60b5c1d583a90eae16ac4368b8d0b26209c2d98ba112d5086643582d710ca0ebc2ca88550eae13942d982b7069a0d2c39487c110021bfc0f7855510be2e1443341958c02065416b82d50596220c3c7881b03e620b42df8307056a1a843708b531b7a21620f9c3ab0752174c5c687370b5e170a0cac601032a0ad45a4837f06020d2c1a481f310121ed43fd83170ba631243cc41f38c0206541bf8349169206242ab86890f7207bc6bd8484832b009435187030e5a19b42da81f3004a21d41d583a7032a21ec28b8b470fbe0d444034195832a0f646fa8218832b065410cc7df03120a5c2b9832883e71804351872d0b6a220c35286f70cda0e9c289887b03e608640ca85190fbd08661ee83d90ae62aea0f9c1890a321f7c1018e6104321e3c1ee81db099e12ac3d540258ea2211c16d8831109a125442782d703e6154c30088510af6223c0118017003a00844b582b51692208c18083170f7a174c62480248af72144418884f05ae06241ff8023002e007401081b3037e06ec01287bd06da04242da87350c4625ac41185d3069f04e462481a7065a028411641f39062211c42782d70046005c00e80210c260d3c0df81bb038200943de8781067e0bfc40781f310462e8437d434f90a60d3c42782d706fe1a7c5de86a30e5a213c2bd85b2892b1d4416d884d092a20c4423884f05ae180442885530b5216d439487350d22188c337860b0f7a359418083131cd6203a305c75105b620c44268495109e1804428855305ae16d43948691021206240e9860a8cdf06240d981bb0f7a0424305cde70faa09fc13e87eb0ffa089c27a88228b53213c428883105ae211c42184a71b9a1ccc37b85a903761ef42e6c1ef08f916a626688468aa7121c418860110a20eac1d4855306260c1c40788230b5e2e322a9c847109e20c430088510b261e043b587350c461cc433781c105ae06241d583a91ac2239c1bd87bd0ffa0d242ab882305122e3411385ab0ea512564188613092a0eac1d485e315b9125642782d707520e9c24a85cd108637343948b870aa60cfc407830310460bfc3de8b431bde21122a9c30107fa0fc40118017003a008401284bf06220c1440788230b52154a2e6c3010046005c00e80210d2e39ac0128311101d12561d58023002e0ea400e8021090e169c2c785cd10460c1424a802485b70b6c305884c8eab0ea41d382c108e50b6e16d8605109917ce0c4829500da07944a842db8ea217cc3ea885110a616e43aa8849109e183c16d85550b6a1ff439483571ca91d5642888530b72211c0c48023002e0074010884f0c1e164c14c85b10e521cac5de86e10a8e23c43fe87bd1d7e075c48e839d060239344468823064e00922f9c85110a6083c4268957109e164c3a285b90312151c47885f30ffa1ef42a282888ea31d444264753909e1f543f589070ffa15542904751909e183430486031062214442985e985ae164c2d98729177a382a2e1c48110b112ee3d583111035120642783af10e90b7e16b83031a99062616f81890c121dba0c4c2df031217842f38c1a867b0c0c2e1418985be005c1f881890122023c1a083a9074e1dbc3b8860109021d7425d8cc70b9a0bfc394833d0eaa2e1c3b28def16861d9a240c1890ede0b7c1f88017011e024430087750eb21d841a087710b520cfc24a85ef0ea21d942db88b91cc906260c480230042005c00e87690eb209dc16f84810eba16a42e38c7a89031d643b0877105ae0b7c66387350c462d2437d87550ebe0bfc3a981bf06220ad20c4c1890edd0d7640d830f0fe907ce34b8cc70b66165c40841898bd20d743ad88f71236008c16f875907fe0ea400e83f7125212042c18189189207cc116855511da1ecc566878315b91ece3fa87ed0f661fbc16b86d49253008c1ff8928890317a448d82df0aa606262f4818906ba0ff4010892d028e07bc240491b8d2e0b7a47bc2df0bd20d0412448b9869e25ba3d2c22710011e0e11c89fc86bb17a416f818b07fe0d723b9c34112511d6e3ac87608bd31dcc0118021002e00743b485e90eb21d843a9830105be171c3ba8771069e22e43ad87648bd317a416f47738eb2008449c8cdd0ec21d4c3b9875d06222b723b9c2df07560ea42d4858e8eb70e941d484668eb30b7c305876e89771dd43ae875f12ca12ea3abc5a70b8d1a5e2d384948977331c3b84495874a0ea425d8466863b1e0c3d2413f86be042409f42e185b6080c5cd42df85c21d5c34b876f0ee623dc3ad82df0ec209fc3ac82270ee2164c24a42df8ee21dcc2c982e10eae0b6c2d98729177a1dbc4c88023002e007401086050c1a1dd43b488f10eaa39343af82270eb225fc18e830106321d4c48d82df0eb925fe2dc859305b616cc39586e117262d4c446875d0eca2e543a948f784fa1d8430287750ee20d5c16d859311ee16ca34bc77305c21d5c3b882db0b6a1ca45de897f0d2d25a64b487e0927f21dc40a83131071239640c81ad10fd1fce3f98319103123663f281ad0fe91cde1d583a90e6d1e5e3f483130fc91db64b688d8892b12543b045ad8b5a) (q (ReplayFast.packedGroup 6 0xc6407982930e1a06540ac879c832b0eac1d48b8d0b56121a079c18907fe0eac01183a906122e342d5822d0fda1df4079877882b30784045828f00ea038204cc5ad1032017e302860302b206540d38313060e017c40d81f31059017e012819502b2069c1898307062e06d418a805f06ee0dc41808601039e25b43f282e10ba62d3c62482270e5204bc3db87f90dfe197413e809912d2145c40b820703322cdc28c893e83331d2c0cc41cf87520e9c2d681ef0b5e073a0f7c593004a253415781ef094e1e820f7c7ed044e1ffc13e82ab0fad06d61d583a90f361e742e98b8d0e6e16bc10641a7832a00940ac81a7043206d40f788ad10250a262d5845883df05640128195034e08640da82d707fa0fc430084c30b3e0e7c1d385b50e521cac39986ff0dc21bdc0f7874f0f3606fc2558d5f11ce133c2ef82b70ff20f5c216857d0b7616f42ab85010d162cb20f7c02502b206540d38219115a06d61fe83f10c02130c1d3886b0f56206c0df84ab05960ab40da837b0f920d2c0f7880710c2155443d83c3068e2c5210cc195034e167c0ac83ab07520b6c10c886b10360b2c146882d0ba62e341b385ab05120aa4156c3110d450a260ac860103120d341a587c9100e155c2aa82890a410aa60c483ff00460dec15681b303761e3c3e48109069d0a361658189069216fc1878875063a39b429c849f0fea0aa404586810d061a4435082f1051a0dea18ec74106231a14154430f87560e941d485ab1dd6163a10cc195034e167c0ac82d70b660b6c0ca81a70b3e0eac1d283a90e561b8410c85ab0b1e16dc4b185de84331cac0ac8195034e0c4418e8219102a127c39486910312176c29c88d901160c3c405834905e20a346af430f8ba60cb41138c490ff20c3c3db431d8d060aa440943118dc21a0c2cf86010bbe39b42db89e3055214e440588d9065a089c62487f90f6e204c187c1bb11cd0b861c0881a85b700940ac8195034e0b6c22b83f107fa180425e83a70ae62bcc1eb8aec85b7167c42c881105ae16cc10cc72b0d060aa20d3c195004a05642d68219034e2534170885905ae164c2d987290e6a1a4431184f5055e174c16d42e1804a12042cb82d70b661ca439587350d221b8431184f516a60abc2db82db865631243df82d583763592157c825075e20a20d3c3ab075216bc5c6858f129e16dc24f81a705ae22f20d3c94f093e21d42cd85df034e1cea156c2d5116d08662d6860107fa0fc426182190902253c42c421982b218042d6819505ae164c2d987350c460b5c1fe83f1098600944a7820d036a0862106c7a3075e1e9a0d3c69106a506560ac860100be220c43682d70b6a1ca439587350d221a0c3118195041a0ab4417834906f606ec3e5836d1cba207439b85b7034d0ab6300827703120eac1d485d3171a1cdc2d5881d10b603d407987ad0f22076c71787e104fe09f43fb822710110836300827703120c04106882f0ba61cdc40e830f06221fdc59f87ac841b0c0c2d6881c832b0094300888310da0b5c2da87350c461cac34187290d220eac1d483a710ee0ebc42d8195103a16bc5c6858f105e16dc2fd81a70602073e73582ad05823a020d3c34905e20dec09781b3037607043e58c7f0f2106563008b3d0fee397437f82d7031200741fb830106ee0c4418187ad105e174c1138c4910121f2c056827d0fc2145c43e8207086a2cdc3c8825503b628e20acc02502b221043ab837f0fcd056641b8025107e017c0c485d90b26065441c83af1afa20cc39587330e6a1a0c3708621041a20840d385390b5e0b6c3f483011246056415781cf0efe38643dd82d50b960f1410887d2841b20e41d7883307560ea45c685af101a0b447338e5d101a0c0418d81890fd21e7c04582770491065641b85930bb209dc0c483ab075216c439586830dc208342e98b8d0e6e16ac406883301ea1e7c72e830106322cfc3f4405f804a0ff41f883ab07520e9c0ca8837107e017c289883b06fe21042c985b10e561b841068b8d0b5620cc25e84a70a3215d43e98b0707b20b82106c8410b5a083216dc5bf16a639b4419849f129d0836406882107560e941cb8cb71065017e0ca8837004a20fc0c483ab075220e41d7859510661d5c42085671afa1cac39986e10c4208342d7831d171a208429c87e905b60c044918e6b039e0aac3bf87bb0fa6017c16a85ca841b0ebc41987571afa1cac341820c863b1d5c420883f0b2a20dc1d583a90b5e2e3441085390fd2056416dce6d15ba12ac19d879e82b306240108301124639ac045815903de1212106c8410d12069e406876d1cb9065601283ab075206540d98601034e21ac43682d70b260b6c43285b3075e1cac39a88550d06188c4b58827171a16bc40983131cce08343d287f085b721ac300886d0b260b5c0c482db0b66215439a862312d6209c2e983670e6e204c18980f306f2083418e8785069a20043e080a1027239620d3c025032a06cc0c483ab074e06ec0e084950f921e3c1b681ef02122184272851310f60f0c2ba857301ce15fc58281a71d6a132c58344e5892a06540dd87c903821e3c08481bf0f5606cc0c48de703120ffc1d58023074e15d42b985210afe2d1c6904495832a07040dd81b305ae16d439a8623056a12542a984e4835f062400b801d0aea15cc28c80e701be06bc08480748aa70db42ba857301ce) (ReplayFast.packedGroup 6 0x4fc02f818907fe0e94011820f043e376c308413f81320eac1d28119027d06d625d81b48307060c3eb4159907e20cc41a81590f75060e3ef87d90f62056648686d482af1f5c419827d0ffd04fe078805f03120ffc01186110c1e07ac09f8905051d04fe0c480f100be18443078293027e07ac1f88017003a0fdc1d38523027201d462886f90e2a037a09fc2bf05863ba209cc18907fe0eac1fb83a70efa30642b08c9481e3026402f81030c22183c0788139031207ac1c88385036e02ce192802107fa0ce40a283ab074a02cc27d41398c220e440c483ff07ee14542ad893d0ec607a426c40f180be040c3088391070a183c0c481eb01320ffc1fe83ab0752008409c8339036e0c940a285d70b1e02ce2c885ab01660ff41f884c50f5619ac19140b3864a0ce40598811103a202c3cd8335095a0e0a059c33900420ff41f884c5064a05141808189074a331c394872b0d221b840ab80f501e202cc412885b027e0c344a141578f3a1e8c3d684571cd904e602f81030c22183c0c481eb060202641fe83f10756005c2d683890b56161419384c5012a251c19187ab0f2a2e4c3cd411d932e043e0c484dd12a1040e079809881ff095404fc03119c5026604c857307ee02641f88e988133040c04c85a707560e941d48bfa8133043c02f818907560e9c04c860f0c260a642b380e701de06e402e809f00da14844758511058e07fc0c180ff0272047443a88770fb625cc3e14139903a206c3e887b712ea25c208ec5a3023a1f843ef87b10e8a23c208ec2cd08c903fe44281ad103d027e02f810f0132184c07781e300be026430981890c1e0a64087856701ce03bc1ff80230ec624c404f40ef87262b7204fc05f0132184c0c4860f0532159c073876305ca145c087810307fa0fc400b81b90afe0e7402e809f012a06dc22c8591090a314c08680ff023a056409c878f0f5603bc40d41398b621ca439986ff177a18840ab813882b31dec3fc80ef0f31027e02e860f0a2e184c1d283a903020c9c2338591090a314c08680ff023a027c2d887290e661bfc5de86210272055c40488f10f6904e6437879302721f320abc8ef10fa23c43e2409f90f622144038337105902660c483ff07e2008c00b84e102ae183404f852501ce15fc0ac8099048a242a0dec3270129055e081847b00be040c27086110aea06e40c4857f01ce159c08781e3043a2b7433584b70116079c6778342821f017c012818902ae06f4087861103ae078c14b8567074e134c354832915ea0f5c5518c9f15d9079e0c483ff004634820f1c017003a01d45a681b883af06f423d8102821f06f40ab83010206183404f847b0131027e306810e8133062400b801d01ce037c03a82e5073a027c04c41bd80be055c30781890c260a640dc830107fe008c0de877d12621c320dec60f0312184c14c8017075200741d3807505ca0e741628e80837325440c4415780be06241fe83f109c2183c30981e109860e9c1d484e1031207942428473058e055c0c4839905320eac1d385670a2208942904157831207840f283fd0042075c0a08299060200744a08d9d0ace092437881568207040c27082b48207009402f885d020606f42ba88790b86062400b801d037215cc073857f01be17a43f3860d129a35f4394872b177a1b8447887bf06be078c1808c19174a0e720f1c3af031214e444687ed011608320dcc1030ae6017c0de85c3004a21e42c9810310ba06e42ba85b101ce062406f87290d222ef40f185b90a2e08744388547100609d474483630fce13d415741e380be06f42e1802510f2164c2d88729177a21742dc81030a42155440183570bed06f60818609056906e62b3810390e6009204cc5250416146a02fc0990206009402f887282b3079c03680de82730b742e5411d90ea1e1c43287c305ba06e408e4103837a026402f81ef11ba040c1d583a90272146c10585f90b1e16bc30b836107ee0fc421d88e510320c0418d81590f5106f604c805f03de237408183ab075204e428d820b0bf2163c2d7861706c20fdc1f8843b0be6220c3c8881d035a03bc18081590f5904e604c805f0a49043e6eb818882070ffc011810f06d6040a087c09900be07bc0c4852505222372081c1030582062400b801d09ba11ec27080e71dda037a081c60700be02640f78189021e137423d847509c2039c06f805d03c604e444188410f5a218c3c88d7d05ae040c0de8b9e82731ea443f883d02721e320f1c877107221d43c387a702730b5c18b81bd0571043e23d84b70312078c303805f013207bc00e802109ba11d4073857f01162e5c08781a91d2204e456e876d061220720f7c09900be00943ab887281330264079c5a50ac5026602f80f30c0e20f402f8099110222b443f41cf80da38d20dac3a7074a0ea458c83d709a62c5422b8cbb10b1069e15283190f2d03ce02f80f3110106660ca848682b30624149870d002e00740ac40f380be21a404c805f0c2e0fdc1f8843b054a21fc16885b50e561b8407983910726066419c87a9032a252a0ccc18907e20eac00b83890afe16ac04a8857064e0e5c41540f380be21fc04c82d10b6a1ccc3108617054a03cc0cc87f315b9066601283dd00be0d840c482930e1a1e342e587c703ae0e743aa8484832b0ff414440f380be185c1b083f707e210ec04c8189002e007458c831b0616))))) (q (q (q (ReplayFast.packedGroup 6 0x6be0d78af88067104c019820a832f34a45b084c71ba20d541038107032e1b6432f428d8736192a0ffcc6503e302040ae41998a8a07fc572418383060efc0e241838bba240c146415d82ba282209fc4d309d2161c2308de080d305740348aa9030628045db813e83070f5c209828f0092282c6ea8199030625e44fe8221006615d40f8428f8856282c14789da82bb01a411f815c802f126400b423f847e0a4c01983d70a8a104c105ce9b1d1a082c60f42938856365c526418383320f5c016818282bb01a40ae823f9a262b9a0aec069093e104c55483d7052601f40248afd0a4e06646ea8d5b0d961b2412c825717821a644b3863b0d6a32740c88dd1089611ac36d86d70dbe19c434685bd0b8a1a3c29f823f06ea0a9c0ae831e852710ac149828f14990a4e2158d97149d0a46122865880eb103c03a428f8e32039a134c4ef113507ae12082f517e506de222814680d301a4504413f91a625e2034caa9027e2be40db81eb00d2103453d82691a2a2b5a134c413193e3b220f5c1b715f204fc2068aa90996104c0f5814f04d234545204269993e09a20a7cce908aa132c515814f091e0bda0dbcaa915f204fc147829111aa2b3c024878914e608840628035048606da148caa90826327c024878911aa29cc60a8ad8851f10ac129c25315cd09a660a8a4284a72894526406989962a8464e8d1f1d79000e36586d1181201a433284b500060c4c0e541eb99d210346138035015e012c61680710a2a07aa106c18f1c91082e13486c8827f2aa4105820d027e0a3c129428991fa05d406f8b7e83fb00e42068caf19d214d40fe42538092132c20989a70f12263c12989a311fa2b742ee82911362149c67086cb18122f041444291882601243c4898f04a6268c01c840d01f314c4121826101f10a3e024842e851307141df853a84630b4c5b28350827f2aa4106820b03de08c409f841307463adc2158981131e1c644d18253993e30544d2413f84a60a2409f898a851b17745ff4289937a31744c642539552104c2158277193e094c06f81031309094e2098aa9099610cc3658253027f1034214853104e204fc00b42539812104c64f84cb138a30544cd8aa11d7908c620983a3155210ac4c3823113921c6475b89b3132a327c60a89be84632aa4265841318ba26cc21986cb0caa104c64f89bf0a6209c460a8245132a0bb4117421985ea2b7210acbb304aa233a106caa911a62752105caa911aa2be20c1c0491baa1b246ad863b030634a20ffc42b01ce0f5c4d68625149507ce196829c83e31b2c36486ad0d6a0ecc5b583c683df0f6c0218c01120107ae23d8477115107a60b2814f1325079e03f8d3283cb0f8c6764017802e300a0f1c0170b91078600b840283af00bc293807b0826066c7018be5094618ba0decc9314d906e611e8adc836f2da403980770ca6343a0dac8b51ba906be3398e9a8333105c0cc41ad9d6636ec2f08bad097d06a612a8d5a81d7012420b84311ab61b24125863b0d6a34a4263818d09fa05040a1855d01d62e320d3c5dd189a0fac0b5841308621b2c3648c09178212cc1348542800f3b1c11c8006832b08e40ca41999766350474e41958bba1bb20c4c2450279060e35c820707b6387c48b82d9042905861ed802902c105c61258d5a82c308ec6e94159805200b44fa415788ae307a0a6c16d18ad051600b8039093a10341358429080604fe2068039195e2d2c2e88d048273121c08c8484823b15642ff41198b5630f2087c48f0e49040e1228b7c81fb02c444540f9845e0bf465740f59606039c52a40f38a4e07c2001c0fd000603e2078c14d19aa3272059c2f502e23a5c119409981ae381a04ac5dd15b901d60c08b3080bf058411e8086804b149c003853c802f005c1d28ae680470c5c3534021805a1d2200ec02d183d005e07880990aea03cc1f883f70e2a017c04c810f0232040c0c483f1002e00742bf895100ea0084011835b0e1a0c940de40238206005c00e807500be0624309847b0046022c0128833101a03d43cf4025804a206c42c80f50f550096081802505a6017c04c81190b6a1cac3708095103e2074408879b0b720c5c6b7409580be184c081859901e202642898227100a04740ab827d01ea1e62012c7d10fae03d43ca40238206005c00e807500be184c23c847b0132046407883f107560e9404a84fb0a261644011802503060d940d7402580ba009443d881b06ba080c73a40258312005c00e802506c622cc73c87b303fe09fc08e4023908220fc40681a7035900860c4805f0132043c08c89510206005c00e80750afe039c1ff8023016600841184025900a047413f87ce8043017c04c811901e200940c483fd0042022c0a281390c2611ec23c81a9030605640da82d30b6a1ca4348813f0f361ebc19e879c827f2b74182868682730ea41d3860d032a378208cc18909c2184c0f281e1033102ce087809900be16145e881890afe022c0598344821f16b404c410381e2146404c40f180be062400b801d01e204fc08185230232184430781eb027201d4087411982060e9410f41038232088c0c4806d027e03c404c805f07520e9c08181b7037216ac16282528233026409f80f100be06241d583a51b4604640dcc6110c1e0b9477441b78312184430782e31dd104fe09f805f01321f740c483ab074a0a5408c8610827f) (ReplayFast.packedGroup 6 0xeca08ac0af16f9018e5bb806280bf017c31a8b75047a132c08a412f8476052a074c5e11a11026e2778edc803b123c768400f801e282404d8c6d0039026e04d8d3901362b9c08d8af90826273204dc0e9003a2aa404d811f98b626ba08dcbb7135d03a600e8aa918b626bc74f823d01d2293208ac1630bba07141348c8e81d711a462f40e9817a2b741c78c991a49033e1cd8cd080d308847544023806e033a00ecad7001e2824209802307ae00c400e402380462b5a013c9cd1551008e5738069004e008c57e405582e6015204ec4cb02c63a52011c23b004602745548dcf09de167204ecdcf02e613bc02a8eee804708ec209809d0046098c0b0823b03ae26b2011c0230476075c52540238a4e08ec03d841300922ecc12a8bc30c7a190c2a789a90c622f044b3867d0866021c76285c1050639142cd802280c717743c58be0806700bc0cd402795ce01a4019806301d6102c22f83b900222edc007842b004e2aa40708bd91a72260a013c40b08be0ee40138dcf09ee13e427784d51846303c0a4817f01062b3431b871101d1018e034803315ae018c11d8413052602765548bc515f1018e0b089ae806700cc0318bb715cd01fe2f5815080c700cc031807f1606373c27c84f7013903a622f840b09aa03a204ec049134602741ed8c23159a33cc44c8aa880ff03ac03f89c681d7102c22f8dcf09de13e427b83b9004e104c11d819b1c06132431b871101d3299c2a14063806605740078a0102e6003c4bc89e707b6018a019caf915ae00cc0348ae7082608ec5e28aa9009203ac12580e916c103ae209823b178a2aa409380490ace32846618469089a2f7431786b5079213f42ae851b0bf231ca074ce2b0c86083c33e828306de159c29185590b01026e01483db08261c7c69a86c90d9a18ec5f7407f80520f6c2098e1d0e3e34d436482791b4d00ce019809b137600cc04d807f029210ac007809701b6104c11d80870c621b2c21989d5001e132c5548567113a038e12483390682334a04dc1490e4201a2019c03300fe10ac007809701b626b40b4812e80ff003c4be403388260f6c01981b302ba352c014801d15a901a60078a0880670f6c031854507b61c7c08a86c8803b08ec69a400f8102003c03f808102fa0572007c15d001e31ac03f400f80fe02040078c6502b9003e00783d707b6271c689807e801f01fc0ff809b003a00cc040800f17d601a204dc01d010201fc04d8b8100d1026e04d8bb700fd007611f807e801f003c03f803302ee12642078081003a115425f84d502b900762098981003a2912007c07f03fe003a04dc07f006605dc24c80e8801f2b5c024807f006605dc24c8413035210c4364863b013606340a080e3001e03ac4d8400f8826012421886c90c76026c35a8dd1020e131c366862b0d96356c12682510746003a075c07f006605dc24c8413009210c4364863b013606340a0801311e608d435a84c709fa1b2c5e0808102ba103c26a84bf098611842ec854309de14cc2b380ea801f01f40158cf7001e046c2738bb481d310ac5bf8c7901bd01fe57c808100fe05740748ca718b6047a074c081078205740748927024e04f60268cc317563282074c0e900fe047e1ed83d7138d03a6040815d01d210340618039023e049c65786d31c120bec11984e106d103a603f808102ba0f6c0bd89bb01d201fc1ed8ea315ba05ac0ca40e981020f040ae8b4b19d200e4206816f011e13dc24d812508ba03a417e814303a62c6a03fc07f006602040ae8beb149904be2b38890811b05bc0648b7e80ff02040ae807f006601240b780c90486356404683f5002a05c4116407f95ae01fc019871f0d9218ec35a8049035206cc097819680ff2b5c019816f009206a403f815513a22f344eb8235182a04f44e2415580fe01240d48afb082610c436586ad009206a445f8ae880ff00cc0b7807f13a22f3411a89ad182a04f44d2407f882610c4364863b1a5206340198155033200d403f4155882610c436586ad0066305445f8ad9047204f203fc0c300fe305a09ec41308621b2c5e080490352069a08ac63b0d6a065a03fc019124d00ce01981b303e100ce03f840f155205f45ac8ad703e201fc68981150066010c13b842b14e6039c51581a90c490456031803380fe319413b842b0066260407389c68067271c02481a9006501fe09e8af880c700ac02180e500fe104c1d1871f0d961b2436686b9001e1ad43158d8500c60454273820500fe07e430d86db0e1213fc4b3849108d504f6040815d02aa329c09e4155810205740d78a8f027a06bc62d89a7008600ac12183a3091e03940aa828f036a2ba2147c2610a621872105c4cb155104f609e8ad6840f2b740bdc17b1c4904f6040815d035e081c105813d051e098c515413d94e6103401c8a2b016203f40488235027a263c5388d5514f90a3e76a8a308417081c040815d035e0a3c105429384c62932147c40d02aa0e8c52680b101fa2df40c4848f036a065456f420b84163b54522420b82aa039424783a3134e2914021802b036a02c435c8ae909fa14c42148bd904e2159400d89490c39081e040815d040e104c21886c90d6a18ec02481a90366065a103c155091e01240d48413074610c46ad86cb0d9209341288c090caa079c35a8cc1192214ac29484c71ba213fc38087070d261b741778def1b21)) (q (ReplayFast.packedGroup 6 0x33345fb83af025d046631b81190c5d03ee07d8a4881ff2bac52480ff15ed05e62b3807481f718bc31d86370e3619f44ce804515ed03de24780e51982324425980f701f60df416786950c9e172a0aec5d91d89054e2478a92829b105c5e3413d8d82021a05bccc500a202da094c3ef07f204a208ec4d30359046633e871b0c760112077c4ef0a6503a630b83610c1d009611c8024816f02dc7728477184e0fbc1e740e3881603a206dc617023a185206ac18d16c5030e0b68e15029902de6a783ef006e34c41de40938476281203ac07515ad01fe2848dbf0a36083c277820480eb2bd406180b700ea03540be8c65081e024c14c807f01c6036c52640e382fa3194207807f09aa003c24f81b30a8a2934284869d00763ac44ad895d1ab6133412686f50e06140a03fc4d514b6271c0d6807f007a141c56e85230a3608e410784eb1c7a14bc593824b1915036e4d78b1d15f9024e0be80e701622fac4488a8f02a6024c56e40d595ea030c06d81a301aa0a6206dcaf5001e030c03a80e7143a2c7c11d808b138e321c31b8711027a2ca43a3850d164e0e2c0ae8ec4818702dc68980b7093e01d40d98bb70186036c26a845f118622ec0f888ca81872bd403a8179053102de07180c3016e01d457a80fd023203bc59a8a63164a2c744ea40ef935e067c20b803d01de0f7401680210a3a307a077c0ef164d067e52d8a6509c20e841ee802d082a212c6a8895b0942307a09ec12108de3282077c52704aa2dcc2a7863d0be22f042c08ec701dd046614c84250a1236a411f850f0716146c2c085fd051d03f649381271df204f2071c0c315ea02dc03a80e70162003c58f842700ae1cfc5dd819f16521d1c270850d0925030e05b807515ea038c0618299169613bc13c89af15f2293457e84630c7a2f0476e8cf915ba08d444a40c3881a030c0f6829881c703f40588b7f169613e41598299084e015c6b6873f16522eec1368bd503a2145417540b795ea046405b80e30347036c0eb40e3816e06bc08c807501ce28744e38c870c6e1c4459487471bb21434593846f1b3e0e2c0ae40b7835e2bd408c807502f2036c05b89e112fa09e401e8a290a4e095407988a30a9e13f42f8852303f2160205bc17904f2038c05b8a4c81c708ec44e8b3502d2038c44841798e8e2ca42868dd908de1aca08ccaf500ea06bc04580d59aee293457e8a09016f247c10782550476236c277851f09fa044c38b871d0c6219145e7408b816e035203acad715ea06bc045811902f201d406f8d1303ad01d66898287149a07fc01a84d300ea080c2f682230bb2185c0d1860e850f35dc57e420389a63b8429184e9043e04ac091850d1b96183c1b082c880eb134c03a83f9055507fe11a82390cb22b720d7c29915e9022e0458af5023206bc06f81d7850e22ba0d7caa915ea05e408c81af1aee022c0eb41e384aa044a0ebcafd15ce2be420a83a103ae327c766408b95ea05e408c81af0116037c5be8235169613bc13c8a4d004a2bf2045caa9081a07b46bb8ce9169600e40f1808b046a08e45e68af9149a2b740ba821b14f5022e277808b0996298c0128b3483c7014423a847b07a61454770408b89de24d46dc808b166a057c47f41af955207fc0078b2b14ba327c56e821b182a2a4a08cc0e715ce2bd40bc8299081a109c6748b4b00ae0f442838dd9023211dc27c81e308ea183c2e781af03c105e60bc8ad683db309c7728d4e82f32bd40bc82030526037415781ed054a22bc156823b052e0f746e389d9131618dc31785ed0cfa1c6c44942978476296c59389c70bda0ad464341ed8552134c12482ab052e07b215ac6370e3619f43178a5b11262c9a157c293001e037458f8aa903fe287c018819b0476132444e815b1122092414bc5eb0672185a149c0e715cd080e0bc8af5040603740078297054a0a4a156ca1d07ba25f2155c92117ce11b428685070bc6185c1c2838d032d0a964578d77050f3ac4573420381ce2adc50e8b250476003c5e28b1f0e8e38420bccaf50406102c15280dd001e05e45db828701d3373c22f8d1109ee13e407484530b1d05e65db8279001e2aa452e81ff143e272c11d8c870052227431780d10c76132468d845f049205e454942a5854a2edc070800f050e109c6b683b71aea08a4154c89d04762822143cb2f143e272c11d8286854f30cc6ba42a58e8e0a660078aee84072bd40078203052e09e4149429795522cac50f81ff1ced080e57a829701c20a4c3a38ed704050a5e57a8037040635dc149cafd15522be450484151ced080e554800f1656287c105823b02c6391c5e2863707ca0f9c3888da51b35011611d852704aa107446d891f16e62ccc5d98d231c8a15341018df5008a0d6415d428f9a8632ec66142879b12321a13cc509084a0eec658855b0bf2146c2368c7284d300b41ee8e8c845b0d6c117401f9882007c11640d581aa1cfa131c48707aa301a11fc46d079908b62c58ee681d3125c074420587ba23320ffc413182107e6143876283e3165c3d041d7882a3ada0e9c07d0d8d06be2e8858f08a2113c24141a780a219420ccca5b156e063c5474185830a0c9c62041979a06349c164419591f2237c13e88f482e7169c5c841718996268202cc69d00b22cec6df416b91ae029a0b0c4cb14c505762ec8cd282ab314c73c415187b2326a0a5c02d186a) (q (ReplayFast.packedGroup 6 0x23403f8aa9081e05f46ac407f80060f7403789e1000600840078a1f00fe28a2010c41507ba3754364863b007a199c0108d5b1912040416c825904ae2e9a046c08d18ba000c06c80c301920f7404a40c980060324046407f8ad601fa064c0c9001e0f740938b79051a29d206cc0c3001e03565bc8aec81872be4001814d005a0f740ab408d80060724046800f015b2de450f40958dd62aa2046c0030392067c001808d03920f7451483a1085604d450389f1036a3b0c4f3408d800607244528a29005a0f741d085271baa281c4ed8c1f0d9601f44448bc107da129429f4059876e0a9a01dc059033d000e0018ae6803b18dc38d83950225000e14c800301c62be2001c00315ad001621581788007000c002800f139500160018ae7003a31745738003000a1d1c00e400595ce000c00e803b190227647518171093e0c8c2158005026a25da01dcae70006007401d801d13b2320420a81710856097c1208411029204d44bb802f1d2900ee4ec8c81085604d44cf8efd12ed007600e805913b10076056842b003a00ec1238289179a05247518171082a10cc3658c09154212ba00ec0ad011a329c0b8841508661b2c604809503d2267c00e8a6c812b05c4751809509610236046841519d211540b884330d9630242fa89c2815b25f408f8415139a268200cc18f021d001603d84150e46001474a400395ce00640018c5d15ce00640018299018610ac09a852701b22ca420a80d5031a27ec0b48d870c5e02b40de40d9965213f402b80bd1d4a35b412581130e361b3c1c7854519c213246da40c3893e10ac09a8c8109da030c67080ff1b1d030e36586310185035627e873f034a3084125828b02261c6c3678ce10992036a061cc8d13f5000e20a842b01860354001803b0512053c51e40038186035465384150072103468c814919d2115451e8add0996000c71b40d58186035420a8247007a036471b86c918c607f206cc03b155103566538b4b09de149c20a8add1552177471b86470a75000e08b80028187030c07f8a08818710ac06180d901aa278407c8d8f19c103e6120803d082a1b2431d8b6d04960a8206ac4150052027455440c38a8a15d4067824104ba0bcc73e8e23045d02b612f82410456388c23f403b8192222a00cc0f9003200ec0e3812901fa2b2a01dc121003303e43a38ae701f200640078145143d006657380f902522aa4105800f0032352431a8b7502c600a42b58153018633242578add0bb211541c88be30c2217f401d81d503560434241403b885209ac056801b1c1d00666a486350cc603541358d490c6618ac01480810852127c056803b022e0184107856b085209ac0568011093a157c28280190dfa2d34092849b1b5e09ac21480ad003200441dc83bd093a0fcc27c84f717ea051c0a081850a2a07ca094c2731902048207ccae701f22bf2090c00f165d03e607c84e10ade0e6c2c085fd0bf204a427b81390242350c59d8eb8825315bc1cd85810bf217f40ec851b024214147604013802632ba061c23d018503e607c812902be2b2c7558a2882bf04a407c800f00b22aa47558a1e80b310942b5850907762ea402c412994ca003c61840f9994e03e4094874d155104a60948a3f099600ac08b8ce908aa3af43268d00825304a455481ef14b904a621280390ad6142402c849d175103e607c800f0072103424f8129152a09841218d1903fa061a094cb79153903e6554802b0996057c0f7811702523b242ee80f9007a33a422a81c50cc21b9437483730c7618ac6e280610402096c1a840f98072103407c8a5e8253045c0af84cb005605bc2ee817f082e00f46748455038a198437286e90dde0dcc31d862b0cca06446e28061040204a20bfcb79149d05be47e8adc82d7109c02b846f02d504a601e802b022e018411881ca824f05bc65940ff805214b456e40fd89961aaa07dcec704aa1c4c33f8c4280c706bc031803700ea069c049c5170a322f9c1f78c2680c7018c56b408b8e5e34d420a8a5680c7018c512808b03a22894591406381f6018c0498c651439024e0318179012603ec632893b148a003c632805d1bba0214397863707be1c6c35e86ff164e236c48f8df503c503ee03180fb18ca282207dc09302f2018c03a84db01f6014407e817f025237041c985eb079e2f9c22685170a1a184c2308baf034e1a241b6801504ea2a7a07ec06302f2024c63289ff01f600c4042862f0c7618dc33e8b1308c2116c22a8c33095213bc6f48c2304a62c4c26d8127090a2bf412a8d2305060a040c6836f041e2ebc29084b90796078207dc00f006208ec0428a4702322bc2049cae300c6024c6328a048127018c0bc8c650126371c07f83c101f5018e07e80630116068c57a81d1801e2c7a0d1c0e700c5034608c8c8480c7018c50e817900c608ec6ee80850c6e1c4459382b51b3d018e0318a0702f22bd40318a4b122a371c31b871b0cfa00c420b80d10992049c5898ca1089a24dc65d81a305020a0c107836f0a42184c27e85f10aa22bea031ca0900c6094a0d6c00f148d03de11d81190109018e57a841700620a640318e1302d2361c31786330c6a2d6c3248b750992115c1c983011aee01740938b13090a098c22689370b06184c6ab853701ee29ea031c9ff00c62b720d1c25515f5067e0078a02825f003c576406382da177472080630062) (ReplayFast.packedGroup 6 0x9c0198afc804f007413b8026801f001c00e823b082e008c018819b02ce18dc33e862f0c7610ac000827700c62aa4019800f02f22bc2019c2551a4606ec1414023803a001c0018001005e380c0118d7702322c9a00ec01d15ad00966768b34803b00740008299000e00dc6bb80251b8e18dc3888afd00d20002012c23d0062105c04e8add00ce2be200ec0071c9600da003c0010856001c0018252800f001c504801d004e00cc57c821b004900ce5048033003900de0018ae680670a44000401d800e000456e82991aee009c01980371622007459a4037882e00dc71b8af88067001c00082991aee2b740198027082e10cc57e80378d9e19f401c8ad6806728240038001053235dc01b80328073095462140378992103c0008035093205dc72184c3046a176456b85ed15f900ce0008d7715fa009c56e841715ae29ec11c837704aa0832013c42b0002018c55440079412000406280350442001c5b48e5b1a2a090c738829b081e194c0c34025982a29ea011c00303a10076265807e800f316c00040058a763b641da4003885600140bc8002800b00140018e0f03f6006c0038001006e088473c4005800a00046bb8002800b007456e80050006000402f8023155100760078001176e2caa003c24105e63bca002c0010006345c01d400380022edc007801d001e0094002842b0002001c05c806304162aa4585800300662882001c23b0005009600780050002001c05c8025082a10ac0318aa90072009c0dc8bc48073001c00080b90856018c1058033815e10340258037184e01cc0388ce908f614644614027885600040318aa9141a327c50a4025801e001c0128415000202e4215800100c6009a012c007000a000450180af020500760028aec800f00140978007000210ac5548c5b00c5001e0038005001e00745858a5f082e086c64f8a95162e305473b8a20803b001400e81ad099633843658bc11812060c20a8133081a003c0008c2709de36e411a8bcd14ea05d456d401d800e001420a800f033e2f1411d8ad0800f001c0028001001e297c7558d171441001e0028007001e10542658e13143d001e68b8000800b0014000805108562d9c0314005800a10ac00e8025000e0372012c0b70001007657c8afd000a0534013801d000202dc06289fa803b132c000805104422fa400e84ef1b7208d42ba800100a208845f480370da6148c091850d02aa0974116829c803b014432b40039c8e18c436584cb08660f941f38002800b000421580b90009001e03a800119d22d2c02880930a262fa423b8df2800b01d40008b291bb2014428b85131d09000e00080371c8e058c6d04001800201044e38059007200140008003000e0104068898a800b001420a8038800b00940028007003a015400e8b2909fa3764236846f0002000c01c8007000a149c01984c90476010428685071cde0e2c2f186130be215246068716803b2ca427e842700ae001401c8527006613240008003000e08ec043801d0c6e092c388871b126614fc2a485d90de5001600780411396001c0408001000609dc21580e100660104213808b011a1ac40028dce803b0004001823b003a021a01cc04113b100ce0208ee30002000c0198007800e009600780411395001e04a8007008225f2003c0391a2201640208001000609dc2158b4b09de02f4055800713ae00944e040078082000400189d9000e2b72055c17b015502f6020898a812b010404a897c8157037c081407f847201fa020c0ab00822822055c0bd00b202ac68980c315fa00040018a4d15f2001c10340c3829a33a422a8b4b09de000400182770856037c5be8b7f046a05240618cf91b721c2c31d846302c228f2061cb351596132c6c940ab815602f60008ae681570a6404acb4b0002000c13b842b1652144c03a407f993e059438740418102010414c4059800201fc00140418002000c020807f15f9010602080010006321c317863b08c62932020cecb165213f40008003190e18c436586370e361c4413b842b082a149c0208d9f19c2152412585d9099217c46b68c2118520382020c01d190d00863628d2c800b13e402c4001808209dc002802100022762010c0010856008413b817915f901fe215827702f1000603f8eb10002010203fc42b008209dc073807f131502360b889d4811705ac6ec407f8856008413b80e7163a2932000c25500fa003c20a83a11baa06a46a88e170d9e0004023871b1d1a307c59984f309e234b422486e280cf17ac1c8857509a603a46674041935e008604a84d3085601fc00183ad011a0f7421886cd0c560084134802d183e168422a80e701be121c45881111b92019c0208b98804301fc2158003012a00b41ee83ad09b6022c0be808d183e09a422a84ef1ae613042f38c2302f237a4010408b812a01fc2158003005a0f741d6808d183e11546e081790856039c01683dd015606e404540218856039c0078a5100422c2a055c42b01ce284c01089dc812b025403f8b0e812b01fc001802d07ba0eb40ab808d8856105c07a407f80fe3174001808d001e072450f408d800601fc046842b026a0724756408d955209cc05e825f0aea033c04681a107f602aa046c25f073615d406785811d4a1a24612407f949a01fc0468003012a0f7401681171672189c6f1862909921ab41d884550baa29ea04ac07f0486)))) (q (q (ReplayFast.packedGroup 6 0xbc22b806919d900660438013002a00dc00c8afd17ae18bc31d86370e3619f40228ad6803315dc069801918e1012601b8405083e004a00ccd4508f201e200bcc590131004e009801580722aa2009c013015a006400b8037080a134422f8c4511c600542bb84f909ee27bc61183fb18ee12f42ec8773006e238c277852717ae18dc56e87110385004e0098aee803f149c11e8b6e802700bc0358d470c5e18ec5b0824b015a056c024841d19f6063401b801719fa101401c808100fa01b40c58a7b0cd2007c244801280db0064056802f1a8e18bc31d8b610496056c024841d19f6063467e809d14f501ae01b8017005e33f402480ad083a0064202815b0072020403e8a9917ae33ec317818d0c7619a45b084890496027400f818b0027004c0a04017802e2b9a00cc01700d6006458f406b80da0066024801900d600bc03b8d470c5e18ec5b98ad680ef01dc587406d803200bc0448d4700da18bc584863b08c6272a044c06b165501b601b8d6309de006446d8b088033021c597806d010e006400b8b27005e351c317863b1a5206345b0824b0c6a2dd431b871102b600dc01c8081012e2c4411d801f119210140d88541024a177410c86e680db021c0358b348033021c035802f00da030c0368087005e351c00c862f152a18ec05b8d2880db00bc0368d47003218bc31d8a8317662a4a036c06b005e01b407b8a8080db01ac0178cfd165501ae043801702b600bc036806b00ee2b845db823b012a2494044407784aa33fa035c06b002e2c9a035c0370072020404b806a80db005c01b80390102025c581806b976e232200bc01701662b5a00bc037002e33d45778c75135d005e5778c75002e26bc5eb862f0c762d84125815b0c6a198c01b80d30aee088463884c900ed005e0598b0f00720eb400b80370102025c67684ef17122bfc2b980d70a360874035806d0a2237c46fb406980d213c4279848b091a1afa05ec0d317d902ce1d6801701a22bf2034c069076102be6418afe807300e401b401f8b06162417e801e815b021c57e409389c62b5a01cc08715fa138c01c8ad680c704446fb4039807200f4017891880a30bd445580b28073018c028802f0a8a00e462d802680a3018c01780870072316c0284063810e018c62584e3005e024a04fcc5b0105018e62589d88073018c01c8050810f005c46280368107312c031406f95ba08e40194017815e005c015806f007a01f402a84d709c615b406580ad010e085c041862f0c762c945818a8f018a08ec2478b1f0746027c5b04087815a005c03780af00aa10842b484df08760fd42b680cb09c6135c015803d16062c940628e03047605a458f862f027a106c35a818d0e7a092c2af80b309fa142c0438c0a815f005c056808100de015402e8097119201bc55b801700de015426b80ad0056221c041862f0c7618cc31586b50ad2108401e811700c2083c5bc8b1f08362d8412584dd08760fd42af84fd079211a457f847d019e32ea056c06f00aa108477a8a1c813f092c06c406f802e02b401b806f0e4e0f6467684ef0ad232f4577406f806e005c0568081015e017404b806f161e027c59580c5119101be03783d901a902b601b80af002e03240568569084215b426f80cb18720fd40628151143d02b600b80af006e02f406484e3195a27ec46080ac8193108477a8a26818b137c61c83f50ad21084284850f047e2ea46a1851b1976121a05ec05d01be025c464409f805a380c319862b0c5e1ad431d823b007a01f404f8d291a5e09441268107074208ec1ec844719ca36c40768213197102be26b8036802f005c4d7408785f203ac1e4401781ca038c062801700aa312c55b401781d2015458f81b3002e221c0408b03047603c4043813d015e18dc317818d0d3618ec5928b6104963a4c1f980c915ba302c1bb80bc802f2c7c581823b01e206cc0ad8017015d03a602a88c71439039606280e500a9031607a80c501c603e40748c4b157d03a60728c4b1562059c31786b50476027c1258049083610842b484dd1d260fd475d80e881f3038c57780c501ea03945eb862f0c762d8412585690092135c20d86b503661084298855f09fa0f242348af919da13bc6e184dd1bfa38bc242407780ee0a8c0888aac81eb031407a81790442079401140f582f2038c2b58221027d031606288c7141103a62af856109fa17f466c40e58ae2034c210889f07ea088403c812b02463aec13240c582f20074062838681c735dc4d740df88123a4a06ec063004d036601780e5026e07dc30c40cf8b0e32d2064c2f5036d030e54d8cfd165902f62ee8320816f063c54e40af812e066409e8a88802f10842038016808f149c12a841d06ee08e410a8c431c9219dc33a8193178218ec361853f19f22dcc7438b3309e2011c72b8c050a0102ae0f3863d1a7d027661d840103d500e607b8038812b03dc4da409381ee268a000c001152d023600089e881170004562407f800227da034c00107c1019e0008b0c80bf0004511405980022c8202ac0011645014600089d280830004575403b8002273a01cc001136d00de0008af4806700045694027800226aa012c0011549008e0008af2803b0004502400f80022bda003c00114c1000e5a684ef0049000600180010856094c000800f1aee001c00e802302ce18bc31d86370cfa105c018819b0476) (q (ReplayFast.packedGroup 6 0x10dc20383f300be01b44ad895912262424169827f1256027c4b080b705aa1a8c3968e5f12bd02de1138236813f24ac484809f044e23ec0a1813112a9027601f84370872256c4ac81bb038206fc48488d111f6018402389450696257c30b82ff067e255416f8952807f00d4036805f00e610e42038437007e018404e40a1841202da04ec24b041e256c4ac8909069a06ec03c80a112c202740ac8079050219dc31886ad17f227d476f89f88143056403c824b041e02844958281044e0ccc33c895512a618ac18182cb00ca28641bd40a180f2027611d89f0807f10dc21c807300be01b401a895b12b2251430b803f04f601e400581c10156029c46888e90c2900fe495803f037e027447d403f92560ccc4a982cb128a0d2c107815912be27ec5fc86330c56019401f82b0813f0d040c5409d86822d02023c945008e256204bc0ad00a90256015804b00e6028202ec05d013901de02e80768127027c4d7407380e626ba025c04b135d019e02d819680a3019c028408d812e157a044c085187d01f6243852505d2146c23e810b16a101e601980bd00da0252005c079001601f40378032801700cc05d800b00f200cc01580891c020232044c033010e01e40158c751c020222005c00b006501e60498079010e230404a4093812600ca05ecb890065021e0438035006502ee0368b8880df101c00fc02b0e29000e00f8002804f009c00140318062000a01ec03d0005005600a8002809f013c03740b9809e05e203ac04f00e900e601c8002816f013c0e740b58fc6000a059c105000502c66ca8002815f376400140ad8006013c07340ab9652000a054cbd90005029e6108002814b1d1c00140a39996000a050c0a90005027602780e081330294001405380a6000a04bc429000502560278ab0811b013c5074089809e2aba043c04f160500ce0278032810b09c40014083809e092203ec04f160d01e60278b0880ef013c11240738176000a025c04b000501c60278ad680db02fc001406b8162000a034c0a70005019e0ce800280c30284001405f816a000a02dc4270005015e02b8002806b00d400140018002008a02cc45f08163422027c0370aee000c0608dfc809b08ec1334049899200be017843c808f09f44894045849e0844140403d988e0cbc64b403b85822eac487403984e22f6429881891a55002e0058002806b101477b4031884602d46cc402f806e00ae2118002804f2fac62e8cdf0002039c0378add011a17743768054803f09bc051826d1bfd004e1ec80128037137401540138086052a004c58d1bf5001e68980548007000c5264005800a0024003800314a6019c05d8b88800f000c00480b9017a001a004c003007600144dc8989002603045f840058012001401185450036007c609824b005e281c01880850c6e1c4433e8cf90e0a0a0200dc0030072001c6f58a59006a006c027804d004e15cc6b480c7087e229c1fd8c51007a314a013c003000e0ddc013403d86b607e411940358006001c6f6814914b2031c01a807300e2083c088803d088613240ef8a3b06ee0a1433d81ca807b000c2b980068073008c2118573087d00be14f8ae4804f312c51d401f8006298a004c0090027137401d40098006004c4c4803b002a00244bd4015884602d42048440802715cc01d400b88123bda004c005190a18dc3888d9f0bb233e4277867d007615cc26e8bda800b26b40028003046a001c5ab823b13bd001611a800516ae2452002c23504ee039c02c823b022a017a001c0090016021c57e80050026000c56e81811bda26ba001c0131a2600140018277002a271c0418d69156e085458f40158026001400a801f1342031c5c48012803f001463289ae802b011c00140138006001413b80dd004e00945db80550026011c56e4013800a0a4401340058006001456e8239015a149c12a8463002a18f432185f1178219f4621828306de004c01284d5005d004e00180ad000a2b7411c8e3d041e03cc27e8018800b021c57e8181081e000c293846301e618f427e803717821ab468984d115ce179401680ef0009000e56b80030012007c01b400380062844001801d002600260048af88027021c2bc8e8b017a134420384e317e21c5400980391bee121422d8de480270b141638012807304b46f382bf18a100be0ae8612805715cc30a401f819a13445f84009806e002c757801f15ae02b401b8009007a118c079863f09fa18ac08b802b00c2083c00c4009803e02b456b800901f6002c56e8c15006e002c6f58998803f002c554803701962e2200cc5730a45005e02d850d08e100362b980368017000c50440098012002c20e800d0013123c293841d0156074c004865b0c3d00360068640802b00f412a854e8027333c14a8c508007020404b8039006e004c00c8017002a000c00c8049138d005600180870032276400a8bd70c720e84001801903a6275400a8bd70c661abc001801307820112001c069002a045c01e802f17ae18cc3158061041e056c317863b16b60fa431b8711006e000c20e8049197e31840c6824b00d601b4547809d15ba2ec400f406d841e02ba035c069002600dc62c8af8800701a40438013006e000c62c8b34800701a40438015022e00f40178bd70c6618ac030820f006e004c24f84dd0af22f4c2028003164d01a601b8039012e020400c88c8808b) (ReplayFast.packedGroup 5 0x137401b4009806e005c01d8385071a019a003c037005a1adc35d86ad0c5a0ecc3828064800b00d401b4001806e000c000800706de006c26e85730c2e00d40d98005001205cc2268485001e333c16282bd125d003e00184dd000a00d4004836f003615cc30b8173089a12145c4802b000206cc2fe800f1bce243c05081090165003e01a836f09ba15cc633400580020dbc5c484dd0ae6185c01a81b31bee11f40858de7043d000600280bb000a000400e809700061034011806b004d00060018005015a004403d803306de024c01480b909c20054180800f0a4e013411d8c8702d22f7c2cd86370c5e176433e871b0c2617c4010824b04fa239c00f80510d5201040008738804301142938c690a961064010401f80ea015c02d80ab0146145c4704015802202e4049803315ba07d45fc86370e2200cc763800e8023000c0114005804a000c002802b006a00544fd805f081209140488c15002229b4034818d156e01245634015800e01e4002836f002a007c01dc0af08da13742b9806d1c35007e01a823b17f2137431b87110ae6006c00f83f50c2e17646cf8ab90bfa021401e808d043e07ec28a8077007601f200ac00700f20dbc00a8acb014a2e2400f8abf07b200fa00ac23b1b8e18dc3888d9f0bb237e2003c0731711001603c802509ba0dbc0028573002a27ec11d803515ba2fe431b8711000e013c763804b1571013e56e8573002a27ec003823b17f218dc388804b1d8e2e2400f801b18aa333c01f836d07b2029c560404b80062f8c00d85fd0bf217bc5c185a500f9001e001801513f600d455a804b1592029400380631711012e11d8bf90c6e1c446158d9e800b009402780810106000c56e8025009e00140b6808100e608e473d400580060094039804b000a02a4564404f93e2000c039840919ce023c0c38073009600ac03480950812339c048808f045204ec0f0402f832a0d041988088800f000c55e83d91569000e02780350172013c6e784ef00aa00d4017800700f2000c03f804d0115000e027845f08160ee400884d3090e373c27b811d03b607340ee80690006026202acd13009f0274027840700a9013e00f8054800f01bc003802f013a06cc02a8d1300b9001e04e8087000e02c402a809f08be00bc0d984d308fa3784243810b08a224bc02c82e70bd62b740278083112d027e6e780750a2602aa003c0b1000d027603780ac80db141c055402f80da00dc203802e80db1344056811b00a9018e03980bb02ce18cc315823b1b6211540378ac9014a2af4031891080c311cc029810d016901260248c2e808f02ec4fd402f80e600ba01fc439007e027403c804700c2))) (q (ReplayFast.packedGroup 3 0x6400384191451004e000800b0036336c0048b2e800300040384009990e18dc33e823b00650006000823900122b72000c00100262822000c01b190e18dc388867d0002083c004801f01362b72008c0110061008e007801d890a008c22680608027004400e8024800f0f640218007114213f4002851b041e13bc0094033809a0004277820f003d00c600e8038805b012c01b402b808e00da014c073006d009e05d8036803300c401b4005803200da001c003000a221a012cedb006d008e6fb803680432e2401b401f95fe00da00ec409006d006e0018af8802f0014593400180020a1200ac0051439004602f8036801f) (q (ReplayFast.packedGroup 2 0x1c00480170002003c00e800d004e0084003800f0002002c00180131bce24bc00282e717c600b406d802e800f000400380230022004e02981090169004600380270002002c0088023003608ec0108de71b8613bc3a14011800e004400d802b1182001c0088001143d001e000800d0032004c50f8013001a) (ReplayFast.packedGroup 0 0x2100520004003800d00320052000c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20864 : (runProg 6 (evenMask 217) (s20864,get4 s20864 0) p20864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h54 h56 h74 h82 h85 h100 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6381 u18 18) u47 47) u82 82) u111 111)
  have u89 := (R (R (R (R Z6382 u18 18) u47 47) u82 82) u111 111)
  have u59 := (R (R (R (R Z6383 u18 18) u47 47) u82 82) u111 111)
  have u123 := (R (R (R (R Z6384 u18 18) u47 47) u82 82) u111 111)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4396,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R (R Z6949 u18 18) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1901 101),(R u128 Z3292 128)⟩,⟨⟨Z247,(R Z4716 u56 56),Z247,Z247⟩,⟨(R (R Z1224 u8 8) u56 56),Z7337,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R (R u108 Z2272 108) u124 124),Z3563⟩,⟨⟨(R u27 Z518 27),(R Z5179 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1500,Z7646,Z1500,Z1500⟩,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨⟨Z717,(R (R Z6734 u18 18) u82 82),Z717,Z717⟩,(R Z1632 u64 64),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1034 116),Z7007,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1987 101),Z3337⟩,⟨⟨Z334,(R Z4811 u8 8),Z334,Z334⟩,⟨Z1251,(R (R Z7400 u18 18) u82 82),Z1251,Z1251⟩,Z2330,Z3615⟩,⟨⟨(R u108 Z598 108),Z5445,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1524,Z7742,Z1524,Z1524⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3835⟩,⟨⟨Z758,(R (R Z6788 u47 47) u111 111),Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2954 57),(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4548,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1123 85),(R (R Z7083 u18 18) u82 82),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2061,Z3386⟩,⟨⟨Z389,(R Z4884 u8 8),Z389,Z389⟩,⟨(R u91 Z1381 91),Z7459,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2378,Z3661⟩,⟨⟨(R Z666 u69 69),Z5508,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,(R u54 (R Z2778 u38 38) 54),Z3876⟩,⟨⟨Z796,Z6833,Z796,Z796⟩,Z1765,(R u57 Z3117 57),Z4228⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4640 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1178 85),Z7146,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2155 108),Z3470⟩,⟨⟨Z405,(R Z5085 u124 124),Z405,Z405⟩,⟨(R u91 Z1422 91),(R (R Z7522 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3735⟩,⟨⟨Z685,(R (R Z5784 u56 56) u100 100),Z685,Z685⟩,(R u91 Z1586 91),Z2856,(R Z4008 u8 8)⟩,⟨⟨Z817,(R (R Z6896 u47 47) u111 111),Z817,Z817⟩,(R (R Z1843 u44 44) u52 52),(R u128 Z3187 128),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4416,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R (R (R (R Z6954 u18 18) u47 47) u82 82) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1935 101),(R u128 Z3304 128)⟩,⟨⟨(R Z272 u38 38),(R (R Z4758 u8 8) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1233,Z7353,Z1233,Z1233⟩,Z2276,Z3572⟩,⟨⟨(R u91 Z544 91),(R (R Z5273 u56 56) u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1505,(R (R Z7655 u47 47) u111 111),Z1505,Z1505⟩,(R u116 Z2626 116),Z3792⟩,⟨⟨(R Z722 u74 74),Z6742,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u128 Z1641 128),(R u121 Z2939 121),(R Z4105 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4492,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1072 85),(R (R Z7029 u47 47) u111 111),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u101 Z2000 101),Z3352⟩,⟨⟨(R Z349 u69 69),(R (R Z4861 u8 8) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R (R (R Z7406 u18 18) u47 47) u82 82) u111 111),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2342,Z3620⟩,⟨⟨(R u108 Z610 108),Z5453,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1531,(R (R Z7771 u47 47) u111 111),Z1531,Z1531⟩,(R u54 (R u37 Z2706 37) 54),Z3858⟩,⟨⟨(R Z772 u111 111),(R (R Z6797 u18 18) u82 82),(R Z772 u111 111),(R Z772 u111 111)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2979 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4572 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z7087 u18 18) u82 82),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u57 Z2070 57),Z3415⟩,⟨⟨Z393,(R Z4892 u8 8),Z393,Z393⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7477,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2435,Z3689⟩,⟨⟨Z671,Z5557,Z671,Z671⟩,(R u27 Z1554 27),(R Z2827 u56 56),Z3882⟩,⟨⟨(R Z802 u8 8),Z6846,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1791,(R u121 Z3136 121),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4660 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1183,Z7297,Z1183,Z1183⟩,Z2170,Z3486⟩,⟨⟨(R u65 Z443 65),Z5093,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),(R (R Z7529 u18 18) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3745⟩,⟨⟨(R u10 Z689 10),(R Z5804 u124 124),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u91 Z1596 91),(R u116 Z2891 116),(R Z4024 u8 8)⟩,⟨⟨Z822,Z6921,Z822,Z822⟩,(R u37 Z1881 37),(R u128 Z3197 128),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R Z6977 u47 47) u111 111),Z995,Z995⟩,Z1958,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z296 u69 69),(R (R Z4764 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1239,Z7360,Z1239,Z1239⟩,(R u37 Z2294 37),Z3589⟩,⟨⟨Z565,Z5361,Z565,Z565⟩,⟨Z1512,(R (R Z7680 u47 47) u111 111),Z1512,Z1512⟩,(R Z2646 u123 123),Z3816⟩,⟨⟨Z729,Z6767,Z729,Z729⟩,(R u128 Z1647 128),Z2946,Z4116⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4516 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z7058,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3373⟩,⟨⟨Z381,(R (R (R Z4865 u8 8) u100 100) u124 124),Z381,Z381⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7429 u47 47) u111 111),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R Z2353 u38 38),Z3637⟩,⟨⟨Z621,Z5475,Z621,Z621⟩,⟨Z1536,(R (R Z7803 u47 47) u111 111),Z1536,Z1536⟩,(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨⟨(R Z776 u111 111),(R (R Z6804 u18 18) u82 82),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z1734 u38 38),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z4192⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4584 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1156,Z7109,Z1156,Z1156⟩,(R u121 Z2102 121),Z3437⟩,⟨⟨Z397,(R (R Z5017 u56 56) u100 100),Z397,Z397⟩,⟨(R u27 Z1398 27),(R (R Z7503 u18 18) u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2472 108),Z3696⟩,⟨⟨(R u10 Z676 10),Z5596,(R u10 Z676 10),(R u10 Z676 10)⟩,(R u27 Z1565 27),(R Z2831 u56 56),(R Z3976 u8 8)⟩,⟨⟨Z806,(R (R Z6858 u47 47) u111 111),Z806,Z806⟩,(R Z1814 u100 100),(R u121 Z3143 121),Z4264⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4676,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1190 85),(R (R Z7309 u18 18) u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2211,Z3531⟩,⟨⟨(R u10 Z472 10),Z5101,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1470 u25 25),(R (R Z7537 u18 18) u82 82),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u54 Z2547 54),Z3756⟩,⟨⟨Z700,(R Z5850 u124 124),Z700,Z700⟩,Z1608,Z2895,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z827,(R (R Z6932 u18 18) u82 82),Z827,Z827⟩,(R u101 Z1890 101),Z3211,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4456 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z6992,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z1970 37),Z3317⟩,⟨⟨Z317,(R Z4804 u8 8),Z317,Z317⟩,⟨Z1247,(R (R Z7383 u47 47) u111 111),Z1247,Z1247⟩,(R u101 Z2311 101),Z3599⟩,⟨⟨(R u10 Z577 10),Z5401,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1518,(R (R Z7707 u47 47) u111 111),Z1518,Z1518⟩,(R u116 Z2686 116),Z3823⟩,⟨⟨(R Z748 u47 47),(R (R Z6774 u47 47) u111 111),(R Z748 u47 47),(R Z748 u47 47)⟩,(R u128 Z1651 128),(R u57 Z2950 57),Z4136⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1110 54),(R (R Z7068 u18 18) u82 82),(R u54 Z1110 54),(R u54 Z1110 54)⟩,Z2053,Z3380⟩,⟨⟨Z385,(R Z4870 u8 8),Z385,Z385⟩,⟨(R u27 Z1372 27),Z7451,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2373,Z3645⟩,⟨⟨Z647,(R Z5496 u124 124),Z647,Z647⟩,Z1540,(R u54 Z2771 54),Z3868⟩,⟨⟨Z784,Z6823,Z784,Z784⟩,(R Z1760 u100 100),(R u57 Z3106 57),Z4208⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4612 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z7122,Z1168,Z1168⟩,(R Z2138 u44 44),Z3446⟩,⟨⟨Z401,Z5079,Z401,Z401⟩,⟨(R u27 Z1402 27),(R (R Z7512 u18 18) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2476,Z3719⟩,⟨⟨Z681,(R (R Z5713 u56 56) u100 100),Z681,Z681⟩,(R u27 Z1572 27),Z2850,(R Z3992 u8 8)⟩,⟨⟨Z812,(R (R Z6876 u47 47) u111 111),Z812,Z812⟩,Z1822,Z3158,Z4284⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4692,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1202,(R (R Z7314 u18 18) u82 82),Z1202,Z1202⟩,(R u108 Z2256 108),Z3547⟩,⟨⟨(R u10 Z482 10),(R Z5144 u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1487 85),(R (R (R (R Z7552 u18 18) u47 47) u82 82) u111 111),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2581 116),Z3763⟩,⟨⟨Z707,(R (R Z6717 u18 18) u82 82),Z707,Z707⟩,(R Z1628 u64 64),(R u128 Z2905 128),Z4064⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),Z6940,(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,(R u101 Z1895 101),(R u128 Z3239 128),Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4400,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R (R Z6950 u18 18) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 (R Z1904 u69 69) 101),(R u128 Z3298 128)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4724 u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7338 u47 47) u111 111),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3564⟩,⟨⟨(R u27 Z522 27),(R Z5180 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1501,(R (R Z7647 u47 47) u111 111),Z1501,Z1501⟩,(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨⟨(R Z718 u74 74),Z6736,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1634,(R u121 Z2931 121),Z4088⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4476 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1035 116),Z7010,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z1988 101),Z3339⟩,⟨⟨Z346,(R (R Z4822 u8 8) u56 56),Z346,Z346⟩,⟨Z1252,(R (R Z7402 u18 18) u82 82),Z1252,Z1252⟩,Z2332,Z3616⟩,⟨⟨(R u108 Z600 108),Z5448,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1527,(R (R Z7743 u47 47) u111 111),Z1527,Z1527⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3839⟩,⟨⟨Z761,(R (R Z6794 u18 18) u82 82),Z761,Z761⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2955 57),Z4156⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4556 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1124 85),(R (R Z7084 u18 18) u82 82),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2062 u100 100),Z3388⟩,⟨⟨Z390,(R (R Z4885 u8 8) u56 56),Z390,Z390⟩,⟨(R u91 Z1387 91),(R (R Z7463 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2379,Z3663⟩,⟨⟨(R Z668 u69 69),Z5526,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1548,(R (R u54 (R Z2779 u38 38) 54) u56 56),Z3879⟩,⟨⟨(R Z798 u8 8),(R (R Z6834 u47 47) u111 111),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1773,(R u57 Z3118 57),Z4232⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4644,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1180,(R (R Z7158 u47 47) u111 111),Z1180,Z1180⟩,(R u108 Z2157 108),Z3472⟩,⟨⟨Z406,Z5086,Z406,Z406⟩,⟨(R u91 Z1423 91),(R (R Z7523 u18 18) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u128 Z2481 128),Z3739⟩,⟨⟨Z686,(R (R Z5786 u100 100) u124 124),Z686,Z686⟩,(R u91 Z1590 91),Z2857,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z818,Z6899,Z818,Z818⟩,(R u37 Z1878 37),(R u128 Z3188 128),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4424,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z6957 u18 18) u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1936 101),(R u128 Z3305 128)⟩,⟨⟨Z287,(R Z4759 u8 8),Z287,Z287⟩,⟨Z1235,Z7354,Z1235,Z1235⟩,(R u37 Z2281 37),Z3575⟩,⟨⟨(R u91 Z548 91),Z5321,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,Z7658,Z1507,Z1507⟩,(R u116 Z2627 116),Z3810⟩,⟨⟨(R Z723 u74 74),(R (R Z6743 u47 47) u111 111),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u128 Z1642 128),(R u121 Z2940 121),(R Z4107 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4500 u56 56),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7054 u18 18) u82 82),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2011,Z3353⟩,⟨⟨(R Z350 u69 69),(R (R Z4862 u8 8) u100 100),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7409 u18 18) u82 82),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,Z2345,Z3632⟩,⟨⟨(R u108 Z611 108),(R (R Z5469 u56 56) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1532,(R (R Z7782 u47 47) u111 111),Z1532,Z1532⟩,(R u54 (R u37 Z2708 37) 54),Z3859⟩,⟨⟨(R Z773 u111 111),(R (R Z6798 u18 18) u82 82),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2980 121),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4573 u56 56) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z7089 u18 18) u82 82),Z1148,Z1148⟩,(R u57 Z2076 57),Z3417⟩,⟨⟨Z394,(R (R (R Z4898 u8 8) u56 56) u124 124),Z394,Z394⟩,⟨(R u27 Z1395 27),(R (R Z7481 u47 47) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2450,Z3690⟩,⟨⟨(R u10 Z672 10),Z5570,(R u10 Z672 10),(R u10 Z672 10)⟩,(R u27 Z1558 27),(R Z2828 u56 56),Z3883⟩,⟨⟨(R Z803 u8 8),(R (R Z6851 u47 47) u111 111),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1808,(R u121 Z3137 121),Z4248⟩⟩,⟨⟨⟨Z179,(R Z4664 u124 124),Z179,Z179⟩,⟨Z1184,Z7301,Z1184,Z1184⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3508⟩,⟨⟨(R u65 Z450 65),Z5095,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1446 u124 124),(R (R Z7531 u18 18) u82 82),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u121 Z2519 121),Z3746⟩,⟨⟨(R u10 Z690 10),Z5805,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u91 Z1597 91),(R u116 Z2892 116),(R Z4028 u8 8)⟩,⟨⟨Z823,Z6922,Z823,Z823⟩,(R u37 Z1885 37),(R u128 Z3200 128),(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z6980,Z1006,Z1006⟩,(R u37 Z1959 37),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z297 u69 69),(R Z4766 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1241,(R (R Z7365 u47 47) u111 111),Z1241,Z1241⟩,(R Z2299 u47 47),Z3591⟩,⟨⟨(R u10 Z566 10),(R (R Z5378 u56 56) u100 100),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1513,Z7688,Z1513,Z1513⟩,(R u116 Z2674 116),Z3817⟩,⟨⟨Z732,Z6768,Z732,Z732⟩,(R u128 Z1648 128),(R u57 Z2947 57),Z4120⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4520,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7059,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3375⟩,⟨⟨Z382,(R (R Z4866 u8 8) u100 100),Z382,Z382⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z7438,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R Z2354 u38 38),Z3641⟩,⟨⟨Z640,Z5479,Z640,Z640⟩,⟨Z1537,(R (R Z7810 u47 47) u111 111),Z1537,Z1537⟩,(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨⟨Z777,Z6819,Z777,Z777⟩,(R Z1735 u38 38),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4196⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4588 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1157,Z7112,Z1157,Z1157⟩,Z2112,Z3441⟩,⟨⟨Z398,(R Z5025 u56 56),Z398,Z398⟩,⟨(R u27 Z1399 27),(R (R Z7504 u18 18) u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u128 (R u108 Z2473 108) 128),Z3708⟩,⟨⟨(R u10 Z677 10),(R (R Z5613 u56 56) u100 100),(R u10 Z677 10),(R u10 Z677 10)⟩,(R u27 Z1566 27),Z2837,(R Z3980 u8 8)⟩,⟨⟨Z808,Z6861,Z808,Z808⟩,(R Z1815 u100 100),(R u121 Z3144 121),Z4272⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4680 u56 56),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1193,(R (R Z7310 u18 18) u82 82),Z1193,Z1193⟩,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨⟨(R u10 Z475 10),Z5109,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1475 85),(R (R Z7540 u18 18) u82 82),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u54 Z2558 54),Z3758⟩,⟨⟨Z701,(R Z5860 u124 124),Z701,Z701⟩,Z1609,(R u128 (R u116 Z2902 116) 128),(R Z4044 u8 8)⟩,⟨⟨Z828,Z6935,Z828,Z828⟩,(R u101 Z1891 101),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4356 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4460 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1022 116),Z6995,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u37 Z1971 37),Z3319⟩,⟨⟨(R Z322 u8 8),(R Z4807 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1248,Z7386,Z1248,Z1248⟩,(R u101 Z2320 101),Z3603⟩,⟨⟨(R u10 Z579 10),Z5406,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1519,(R (R Z7725 u47 47) u111 111),Z1519,Z1519⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3824⟩,⟨⟨Z751,Z6777,Z751,Z751⟩,(R u128 Z1652 128),(R u57 Z2951 57),Z4140⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨(R u54 Z1111 54),Z7076,(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R Z2058 u100 100),Z3382⟩,⟨⟨Z386,(R (R Z4872 u8 8) u56 56),Z386,Z386⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7453,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2374,Z3651⟩,⟨⟨Z648,Z5497,Z648,Z648⟩,Z1543,(R (R u54 (R Z2774 u38 38) 54) u56 56),Z3873⟩,⟨⟨Z787,(R (R Z6824 u47 47) u111 111),Z787,Z787⟩,(R Z1761 u100 100),(R u57 Z3110 57),Z4212⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),(R (R Z7132 u47 47) u111 111),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2144 108),Z3449⟩,⟨⟨Z402,Z5081,Z402,Z402⟩,⟨(R u27 Z1403 27),(R (R Z7513 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u128 Z2477 128),Z3721⟩,⟨⟨(R u10 Z682 10),(R (R Z5770 u56 56) u100 100),(R u10 Z682 10),(R u10 Z682 10)⟩,(R u91 Z1580 91),Z2853,(R Z3996 u8 8)⟩,⟨⟨Z814,(R (R Z6887 u18 18) u82 82),Z814,Z814⟩,Z1825,(R u54 Z3166 54),Z4292⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4700 u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1203,(R (R (R (R Z7315 u18 18) u47 47) u82 82) u111 111),Z1203,Z1203⟩,(R u108 Z2262 108),Z3548⟩,⟨⟨(R u10 Z484 10),(R (R Z5153 u56 56) u100 100),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1488 85),(R (R Z7555 u18 18) u82 82),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R Z2592 u82 82) u118 118),Z3776⟩,⟨⟨Z711,Z6725,Z711,Z711⟩,(R Z1629 u64 64),(R u57 Z2915 57),Z4068⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6941 u47 47) u111 111),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1896 101),(R u128 Z3241 128),Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4404,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z951 27),(R (R Z6951 u18 18) u82 82),(R u27 Z951 27),(R u27 Z951 27)⟩,(R u101 Z1932 101),(R u128 Z3299 128)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4728 u124 124),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7343,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3566⟩,⟨⟨(R u27 Z529 27),Z5181,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1503,Z7652,Z1503,Z1503⟩,(R u116 Z2621 116),Z3789⟩,⟨⟨(R Z719 u74 74),Z6737,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u128 Z1636 128),(R u121 Z2932 121),Z4096⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4480,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1036 u82 82),(R (R Z7011 u47 47) u111 111),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1996 101),Z3341⟩,⟨⟨(R Z347 u69 69),(R Z4843 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1307,(R (R Z7403 u18 18) u82 82),Z1307,Z1307⟩,Z2335,Z3618⟩,⟨⟨Z608,(R Z5451 u124 124),Z608,Z608⟩,⟨Z1528,(R (R Z7754 u47 47) u111 111),Z1528,Z1528⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3840⟩,⟨⟨Z764,(R (R Z6795 u18 18) u82 82),Z764,Z764⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2977 121),Z4164⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4560 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1129 85),(R (R Z7085 u18 18) u82 82),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2063 u100 100),Z3390⟩,⟨⟨Z391,(R Z4887 u8 8),Z391,Z391⟩,⟨(R u91 Z1388 91),Z7466,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2380,Z3668⟩,⟨⟨(R Z669 u69 69),(R (R Z5547 u56 56) u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1549,Z2806,Z3880⟩,⟨⟨(R Z799 u8 8),Z6837,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1787,(R u57 Z3124 57),Z4236⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4652,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1181,(R (R Z7165 u47 47) u111 111),Z1181,Z1181⟩,Z2160,Z3475⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5088,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1425 91),(R (R Z7525 u18 18) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2490 57),Z3742⟩,⟨⟨Z687,Z5796,Z687,Z687⟩,(R u91 Z1591 91),Z2858,(R Z4016 u8 8)⟩,⟨⟨Z820,Z6917,Z820,Z820⟩,(R u37 Z1879 37),Z3194,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z6973,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1938 101),(R u128 Z3310 128)⟩,⟨⟨(R Z294 u69 69),(R Z4761 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1237,Z7356,Z1237,Z1237⟩,(R u37 Z2284 37),Z3577⟩,⟨⟨(R u91 Z557 91),Z5341,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1510,Z7661,Z1510,Z1510⟩,(R u116 Z2630 116),Z3811⟩,⟨⟨Z724,Z6746,Z724,Z724⟩,(R u128 Z1645 128),(R u121 Z2942 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4504 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z7056,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2016,Z3359⟩,⟨⟨(R Z352 u69 69),(R (R Z4863 u8 8) u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1355 u82 82) u89 89),Z7425,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2348,Z3633⟩,⟨⟨(R Z612 u74 74),(R Z5471 u100 100),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1534,Z7785,Z1534,Z1534⟩,(R u101 Z2738 101),Z3860⟩,⟨⟨(R Z774 u111 111),(R (R Z6800 u18 18) u82 82),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1712,(R u121 Z2981 121),Z4184⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4576 u56 56) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R (R (R Z7090 u18 18) u47 47) u82 82) u111 111),Z1154,Z1154⟩,(R u121 Z2093 121),Z3420⟩,⟨⟨Z395,(R (R Z4901 u8 8) u124 124),Z395,Z395⟩,⟨(R u27 Z1396 27),(R (R Z7501 u18 18) u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3691⟩,⟨⟨Z673,Z5575,Z673,Z673⟩,(R u27 Z1559 27),(R Z2829 u56 56),Z3886⟩,⟨⟨Z804,Z6854,Z804,Z804⟩,(R Z1812 u100 100),(R u121 Z3138 121),Z4252⟩⟩,⟨⟨⟨Z184,Z4668,Z184,Z184⟩,⟨(R u85 Z1186 85),(R (R Z7302 u47 47) u111 111),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2198 108),Z3510⟩,⟨⟨(R u10 Z463 10),(R Z5099 u124 124),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1447,(R (R Z7533 u18 18) u82 82),Z1447,Z1447⟩,Z2537,Z3747⟩,⟨⟨Z691,(R Z5814 u124 124),Z691,Z691⟩,(R u91 Z1598 91),(R u128 Z2893 128),(R Z4032 u8 8)⟩,⟨⟨Z825,Z6926,Z825,Z825⟩,(R (R u37 Z1888 37) u38 38),Z3203,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z6983,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u37 Z1961 37),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z298 u69 69),(R Z4801 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1244,Z7368,Z1244,Z1244⟩,(R u101 Z2307 101),Z3593⟩,⟨⟨(R u10 Z567 10),Z5383,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1515,Z7699,Z1515,Z1515⟩,(R u116 Z2677 116),Z3818⟩,⟨⟨Z745,Z6769,Z745,Z745⟩,Z1649,(R u57 Z2948 57),Z4128⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z7060,Z1095,Z1095⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3376⟩,⟨⟨Z383,(R (R Z4867 u8 8) u100 100),Z383,Z383⟩,⟨(R u27 Z1363 27),Z7447,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2355 u38 38),Z3642⟩,⟨⟨Z642,(R Z5490 u56 56),Z642,Z642⟩,⟨Z1538,(R (R Z7835 u47 47) u111 111),Z1538,Z1538⟩,(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨⟨Z780,Z6820,Z780,Z780⟩,(R Z1737 u38 38),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4200⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R (R Z7113 u47 47) u111 111),Z1158,Z1158⟩,Z2117,Z3443⟩,⟨⟨Z399,(R (R Z5051 u56 56) u124 124),Z399,Z399⟩,⟨(R u27 Z1400 27),(R (R Z7506 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2474 108),Z3716⟩,⟨⟨(R u10 Z678 10),(R (R Z5668 u56 56) u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u27 Z1570 27),Z2839,(R Z3984 u8 8)⟩,⟨⟨Z810,(R (R Z6869 u47 47) u111 111),Z810,Z810⟩,Z1817,(R u121 Z3150 121),(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4684 u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1199,(R (R Z7311 u18 18) u82 82),Z1199,Z1199⟩,(R u108 Z2250 108),Z3545⟩,⟨⟨(R u10 Z478 10),(R Z5111 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1481 85),(R (R (R (R Z7541 u18 18) u47 47) u82 82) u111 111),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2565 u18 18) u52 52),Z3760⟩,⟨⟨Z705,(R Z5861 u124 124),Z705,Z705⟩,Z1618,(R u128 (R u116 Z2903 116) 128),(R Z4048 u8 8)⟩,⟨⟨Z829,Z6936,Z829,Z829⟩,(R u101 Z1892 101),(R (R Z3233 u59 59) u64 64),(R Z4360 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1025 116),(R (R Z6996 u47 47) u111 111),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u37 Z1974 37),Z3321⟩,⟨⟨(R Z323 u8 8),(R (R Z4809 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1249,(R (R Z7390 u47 47) u111 111),Z1249,Z1249⟩,(R u101 Z2322 101),Z3613⟩,⟨⟨(R Z590 u44 44),(R Z5415 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1520,Z7735,Z1520,Z1520⟩,(R (R u116 Z2695 116) u124 124),Z3825⟩,⟨⟨Z752,Z6781,Z752,Z752⟩,Z1653,(R u57 Z2952 57),Z4144⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4540 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u54 Z1115 54),(R (R Z7077 u47 47) u111 111),(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R Z2059 u100 100),Z3384⟩,⟨⟨Z387,(R Z4874 u8 8),Z387,Z387⟩,⟨(R u91 Z1379 91),Z7455,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2376,Z3652⟩,⟨⟨Z660,(R Z5506 u124 124),Z660,Z660⟩,Z1544,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z3874⟩,⟨⟨Z789,Z6827,Z789,Z789⟩,(R Z1762 u100 100),(R u57 Z3111 57),(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z141,Z4620,Z141,Z141⟩,⟨(R u85 Z1176 85),(R (R Z7140 u47 47) u111 111),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2145 108),Z3460⟩,⟨⟨Z403,Z5082,Z403,Z403⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7517 u18 18) u47 47) u82 82) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3722⟩,⟨⟨(R u10 Z683 10),(R (R Z5779 u56 56) u100 100),(R u10 Z683 10),(R u10 Z683 10)⟩,(R u91 Z1584 91),Z2854,(R Z4000 u8 8)⟩,⟨⟨Z815,Z6889,Z815,Z815⟩,Z1831,(R u54 Z3178 54),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4704,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1206,(R (R Z7318 u18 18) u82 82),Z1206,Z1206⟩,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3550⟩,⟨⟨(R u10 Z485 10),(R Z5162 u124 124),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1493 85),(R (R (R (R Z7559 u18 18) u47 47) u82 82) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2594,Z3780⟩,⟨⟨Z712,(R (R Z6726 u47 47) u111 111),Z712,Z712⟩,(R Z1630 u64 64),(R u57 Z2923 57),Z4072⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6947 u18 18) u82 82),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1898 101),(R u128 Z3246 128),(R Z4384 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4412 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z954 27),(R (R Z6953 u18 18) u82 82),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1933 101),(R u128 Z3300 128)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4753 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1232,Z7347,Z1232,Z1232⟩,(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3568⟩,⟨⟨(R u27 Z531 27),(R Z5190 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,Z7654,Z1504,Z1504⟩,(R u116 Z2623 116),Z3791⟩,⟨⟨(R Z720 u74 74),Z6738,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1640,(R u121 Z2933 121),Z4100⟩⟩,⟨⟨⟨Z35,Z4488,Z35,Z35⟩,⟨(R u85 Z1070 85),(R (R Z7022 u47 47) u111 111),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1997 101),Z3351⟩,⟨⟨(R Z348 u69 69),(R (R Z4855 u8 8) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u10 Z1319 10),(R (R Z7405 u18 18) u82 82),(R u10 Z1319 10),(R u10 Z1319 10)⟩,Z2341,Z3619⟩,⟨⟨(R u108 Z609 108),Z5452,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1529,(R (R Z7761 u47 47) u111 111),Z1529,Z1529⟩,(R u54 (R u37 Z2703 37) 54),Z3854⟩,⟨⟨Z771,(R (R Z6796 u18 18) u82 82),Z771,Z771⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2978 121),Z4168⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4564 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,(R (R Z7086 u18 18) u82 82),Z1135,Z1135⟩,(R u57 Z2067 57),Z3413⟩,⟨⟨Z392,(R (R Z4891 u8 8) u124 124),Z392,Z392⟩,⟨(R u91 Z1390 91),(R (R Z7474 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2381,Z3670⟩,⟨⟨(R Z670 u69 69),(R Z5549 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1552,Z2824,Z3881⟩,⟨⟨Z800,(R (R Z6843 u47 47) u111 111),Z800,Z800⟩,Z1788,(R u121 Z3132 121),(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4656,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1182,(R (R Z7293 u18 18) u82 82),Z1182,Z1182⟩,(R Z2168 u74 74),Z3483⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5090,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7526 u18 18) u47 47) u82 82) u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2503 57),Z3743⟩,⟨⟨(R u10 Z688 10),(R Z5803 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u91 Z1592 91),(R u128 (R u116 Z2890 116) 128),(R Z4020 u8 8)⟩,⟨⟨Z821,(R (R Z6918 u18 18) u82 82),Z821,Z821⟩,(R u37 Z1880 37),(R u128 Z3196 128),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4432 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z6976,Z989,Z989⟩,(R u101 Z1940 101),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z295 u69 69),(R Z4762 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1238,(R (R Z7357 u47 47) u111 111),Z1238,Z1238⟩,(R u37 Z2285 37),Z3579⟩,⟨⟨Z560,Z5357,Z560,Z560⟩,⟨Z1511,(R (R Z7673 u47 47) u111 111),Z1511,Z1511⟩,Z2639,Z3814⟩,⟨⟨Z726,(R (R Z6765 u18 18) u82 82),Z726,Z726⟩,Z1646,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4508,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z7057,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R (R Z2033 u8 8) u38 38),Z3372⟩,⟨⟨Z380,(R (R (R Z4864 u8 8) u56 56) u100 100),Z380,Z380⟩,⟨(R (R Z1356 u74 74) u89 89),Z7428,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2351 u38 38),Z3635⟩,⟨⟨Z618,Z5474,Z618,Z618⟩,⟨Z1535,(R (R Z7789 u47 47) u111 111),Z1535,Z1535⟩,(R u101 Z2740 101),Z3861⟩,⟨⟨(R Z775 u111 111),(R (R (R (R Z6801 u18 18) u47 47) u82 82) u111 111),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1726,(R u121 Z2982 121),Z4188⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4580 u100 100) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R (R Z7093 u18 18) u82 82),Z1155,Z1155⟩,(R u121 Z2096 121),Z3434⟩,⟨⟨Z396,(R Z4948 u56 56),Z396,Z396⟩,⟨(R u27 Z1397 27),(R (R Z7502 u18 18) u82 82),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2461 u44 44) u64 64),Z3694⟩,⟨⟨Z675,(R Z5584 u124 124),Z675,Z675⟩,(R u27 Z1560 27),(R Z2830 u56 56),Z3922⟩,⟨⟨Z805,Z6857,Z805,Z805⟩,(R Z1813 u100 100),(R u121 Z3142 121),Z4256⟩⟩,⟨⟨⟨Z188,Z4672,Z188,Z188⟩,⟨(R u85 Z1188 85),(R (R Z7308 u18 18) u82 82),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2205 108),Z3512⟩,⟨⟨(R u10 Z471 10),Z5100,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R (R (R Z7534 u18 18) u47 47) u82 82) u111 111),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2541,Z3749⟩,⟨⟨Z699,Z5841,Z699,Z699⟩,Z1606,(R u128 Z2894 128),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z826,(R (R Z6927 u47 47) u111 111),Z826,Z826⟩,(R u101 Z1889 101),(R Z3209 u118 118),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z6986,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,(R u37 Z1962 37),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z300,(R Z4802 u8 8),Z300,Z300⟩,⟨Z1246,(R (R Z7372 u47 47) u111 111),Z1246,Z1246⟩,(R u101 Z2310 101),Z3596⟩,⟨⟨(R u10 Z576 10),Z5388,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1516,Z7703,Z1516,Z1516⟩,(R u116 Z2680 116),Z3820⟩,⟨⟨(R Z747 u47 47),Z6770,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u128 Z1650 128),(R u57 Z2949 57),Z4132⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z7066,Z1109,Z1109⟩,Z2052,Z3378⟩,⟨⟨Z384,(R Z4869 u8 8),Z384,Z384⟩,⟨(R u27 Z1371 27),(R (R Z7448 u47 47) u111 111),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2368,Z3644⟩,⟨⟨Z643,Z5492,Z643,Z643⟩,Z1539,(R u54 Z2760 54),Z3866⟩,⟨⟨Z781,Z6821,Z781,Z781⟩,(R Z1759 u100 100),Z3105,Z4204⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4608 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z7116,Z1167,Z1167⟩,(R u10 Z2135 10),Z3445⟩,⟨⟨Z400,Z5073,Z400,Z400⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7507 u18 18) u47 47) u82 82) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 Z2475 128),Z3718⟩,⟨⟨Z679,(R Z5695 u124 124),Z679,Z679⟩,(R u27 Z1571 27),Z2841,(R Z3988 u8 8)⟩,⟨⟨Z811,Z6872,Z811,Z811⟩,Z1819,Z3155,Z4280⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4688,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1201,(R (R Z7312 u18 18) u82 82),Z1201,Z1201⟩,(R u108 Z2253 108),Z3546⟩,⟨⟨(R u10 Z481 10),Z5113,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1482 85),(R (R Z7544 u18 18) u82 82),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2570 116),Z3762⟩,⟨⟨Z706,Z6716,Z706,Z706⟩,Z1620,(R u116 Z2904 116),Z4056⟩,⟨⟨Z830,Z6938,Z830,Z830⟩,(R u101 Z1894 101),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4468,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1033 116),(R (R Z7004 u47 47) u111 111),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1985 101),Z3322⟩,⟨⟨(R Z324 u8 8),(R (R Z4810 u8 8) u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1250,(R (R Z7399 u18 18) u82 82),Z1250,Z1250⟩,Z2329,Z3614⟩,⟨⟨Z596,Z5417,Z596,Z596⟩,⟨Z1523,(R (R Z7736 u47 47) u111 111),Z1523,Z1523⟩,(R u116 (R Z2696 u100 100) 116),Z3830⟩,⟨⟨Z755,Z6782,Z755,Z755⟩,Z1659,(R u57 Z2953 57),Z4148⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4544 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1116 u18 18) u21 21),Z7080,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,(R Z2060 u100 100),Z3385⟩,⟨⟨Z388,(R Z4876 u8 8),Z388,Z388⟩,⟨(R u91 Z1380 91),(R (R Z7456 u47 47) u111 111),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2377,Z3656⟩,⟨⟨(R Z665 u69 69),(R Z5507 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,(R (R u54 (R Z2777 u38 38) 54) u56 56),Z3875⟩,⟨⟨Z793,Z6829,Z793,Z793⟩,Z1763,(R u57 Z3112 57),Z4220⟩⟩,⟨⟨⟨Z161,Z4624,Z161,Z161⟩,⟨(R u85 Z1177 85),Z7143,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2154 108),Z3463⟩,⟨⟨Z404,(R Z5084 u56 56),Z404,Z404⟩,⟨(R u91 Z1421 91),(R (R Z7520 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2479 108),Z3724⟩,⟨⟨(R u10 Z684 10),(R (R (R Z5783 u56 56) u100 100) u124 124),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u91 Z1585 91),Z2855,(R Z4004 u8 8)⟩,⟨⟨Z816,Z6895,Z816,Z816⟩,(R (R Z1842 u44 44) u52 52),(R Z3181 u64 64),(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4712 u56 56) u124 124),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1212,Z7333,Z1212,Z1212⟩,(R u108 (R Z2271 u100 100) 108),Z3551⟩,⟨⟨Z512,(R Z5174 u56 56),Z512,Z512⟩,⟨(R Z1496 u89 89),Z7641,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨⟨Z713,Z6732,Z713,Z713⟩,(R Z1631 u64 64),(R u57 Z2926 57),Z4080⟩,⟨⟨Z936,(R (R Z6948 u18 18) u82 82),Z936,Z936⟩,(R u101 Z1899 101),(R (R Z3263 u111 111) u123 123),Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20864 ok20864)
