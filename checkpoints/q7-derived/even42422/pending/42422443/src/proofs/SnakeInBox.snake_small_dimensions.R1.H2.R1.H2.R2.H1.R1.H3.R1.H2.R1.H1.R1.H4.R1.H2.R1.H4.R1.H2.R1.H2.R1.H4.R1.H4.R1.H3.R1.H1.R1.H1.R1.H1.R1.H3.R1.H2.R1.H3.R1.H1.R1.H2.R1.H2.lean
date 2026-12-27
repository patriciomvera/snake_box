import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s24193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961632899100) (lf 57349) (lf 57349)) (node (lf 104465350049934) (lf 1080987069293920352) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967087323) (lf 114360215797796) (lf 14967087323) (lf 14967087323)) (lf 2040055)) (node (node (lf 81605370723245044522893318) (lf 1117015862219309152) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1548349) (lf 2023456) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 9445777909713082318918) (lf 8657838173) (lf 8657838173)) (lf 140204578693311)) (node (node (lf 51129505521677) (lf 9371720694350722990108) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027620231151800) (lf 76968632778764) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13282196226605860028456) (lf 3211535)) (node (node (lf 125906229436579) (lf 8264979109117012951084) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513271053890756686) (lf 8560181040999756775438) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140203773255855) (lf 3293521))) (node (node (node (lf 1335435) (lf 1026907585788018718) (lf 1335435) (lf 1335435)) (node (lf 4094074917) (lf 9150621006130030886998) (lf 4094074917) (lf 4094074917)) (node (lf 123709890978005) (lf 15972810794) (lf 123709890978005) (lf 123709890978005)) (lf 8389615707)) (node (node (lf 10182836931263069306884) (lf 7895909108658213191704) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 33538661785629) (lf 13289021510) (lf 33538661785629) (lf 33538661785629)) (lf 140752589668560) (lf 70927023611969)) (node (node (lf 18144022454295) (lf 963880281889751068) (lf 18144022454295) (lf 18144022454295)) (node (lf 1035945575865450695) (lf 108861046964236) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7315742763) (lf 3178785)) (node (node (lf 11745419427) (lf 1026930677881012270) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 1044919782924959770) (lf 14295916691) (lf 14295916691)) (lf 70926084186193) (lf 3342687))) (node (node (node (lf 10134610055) (lf 1080959577409585198) (lf 10134610055) (lf 10134610055)) (node (lf 1466519) (lf 135799081689100) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 120959567364166) (lf 69825498701855) (lf 69825498701855)) (lf 70926889361469)) (node (node (lf 14429642887) (lf 9298023787849274884120) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 16577822828) (lf 139100905971885) (lf 139100905971885)) (lf 16443580645) (lf 141304358969569)) (node (node (lf 999886538786652302) (lf 8264916051025648255006) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 876623) (lf 8781587004781436207116) (lf 876623) (lf 876623)) (lf 13429788191944845590572) (lf 3391797)) (node (node (lf 90068884532266470469812234) (lf 8265105214304626065460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 122609976631495) (lf 90162772344864) (lf 122609976631495) (lf 122609976631495)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 352267) (lf 1135012668542779456) (lf 352267) (lf 352267)) (node (lf 12416622745) (lf 9530433550) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 140752253354076) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664395965)) (node (node (lf 8043618171440365453450) (lf 9150593950447406153752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 639588115048153100) (lf 12953575611) (lf 12953575611)) (lf 9076870068535266394310) (lf 9482770506747171569856)) (node (node (lf 10625756967207516225564) (lf 8486529186987256873000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7449731143) (lf 1044913185855111182) (lf 7449731143) (lf 7449731143)) (lf 69826572574827) (lf 3547567)) (node (node (lf 103365704188044) (lf 8486511185782886891584) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120967193) (lf 17180917792) (lf 8120967193) (lf 8120967193)) (lf 8121131061) (lf 756688309610414104)))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 548869) (lf 548869)) (node (lf 1071961176664227982) (lf 1080990367828803686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070931) (lf 129753378816036) (lf 14967070931) (lf 14967070931)) (lf 2039929)) (node (node (lf 1712271) (lf 1117018061242564708) (lf 1712271) (lf 1712271)) (node (lf 68723839311931) (lf 122057803939872) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 8560289163674697580624) (lf 70925010313249) (lf 70925010313249)) (lf 9445881518900173848766)) (node (node (lf 6241624093) (lf 7896017197248293535772) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 990868890009731084) (lf 581699) (lf 581699)) (lf 128108608659625) (lf 3178773)) (node (node (lf 125906229502117) (lf 1008916279237279788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1513271053890756686) (lf 8707854072781503954958) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9372026984762365821102) (lf 3490139))) (node (node (node (lf 2483134469) (lf 1144001176099864606) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 9372026976508780085344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766813) (lf 1044943972181000234) (lf 139103053766813) (lf 139103053766813)) (lf 16980599019)) (node (node (lf 10182981059645553131524) (lf 6641602569237720039448) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106115557187741) (lf 13959618640) (lf 106115557187741) (lf 106115557187741)) (lf 15772459235) (lf 70926889525345)) (node (node (lf 18144022421519) (lf 1117002669220626460) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035945575865442438) (lf 127552744914956) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15906726115) (lf 3326241)) (node (node (lf 8486285992611741450374) (lf 9150593962542034059310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981902380739747986) (lf 120956614574106) (lf 981902380739747986) (lf 981902380739747986)) (lf 132507192107217) (lf 3260781))) (node (node (node (lf 13356032135) (lf 1026919680415924276) (lf 13356032135) (lf 13356032135)) (node (lf 1368215) (lf 12013633548) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 130855172161606) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 114852675792889672658288700)) (node (node (lf 12349284502) (lf 1008916277895102488) (lf 12349284502) (lf 12349284502)) (node (lf 9298023808194401697964) (lf 17180917811) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15906676901) (lf 141304358772929)) (node (node (lf 8191210140077751713934) (lf 1144024267119116318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794255) (lf 8781641047976964751372) (lf 1794255) (lf 1794255)) (lf 139104127639781) (lf 3408183)) (node (node (lf 59926403964965) (lf 8265006138411358617658) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951382) (lf 344096) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2007251) (lf 3219847))) (node (node (node (lf 1155085) (lf 131954818244720) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 999897533097164814) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 140752387571806) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 18143888236557) (lf 8264852999531353325596) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 8559928838321111941132) (lf 12819325103) (lf 12819325103)) (lf 1908841) (lf 3162371)) (node (node (lf 15235063971) (lf 9150620980841263448104) (lf 15235063971) (lf 15235063971)) (node (lf 7449731087) (lf 6936714440123032567822) (lf 7449731087) (lf 7449731087)) (lf 69826438291503) (lf 3260743)) (node (node (lf 1062952877763625100) (lf 9371954901322555981888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549304248956256280) (lf 1071965570347876384) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16712114405) (lf 954846693215076376)))) (node (node (node (node (lf 548871) (lf 774706006654812190) (lf 548871) (lf 548871)) (node (lf 417811) (lf 8855401042256591503444) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 8707863092075386617892) (lf 16846119067) (lf 16846119067)) (lf 113643749955258445950943288)) (node (node (lf 188435) (lf 1135039056821846128) (lf 188435) (lf 188435)) (node (lf 33539064438813) (lf 16577232932) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 8781695128555888640080) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841393)) (node (node (lf 121508719730843) (lf 7084387479601361141788) (lf 121508719730843) (lf 121508719730843)) (node (lf 1867976) (lf 1152998479010988044) (lf 1867976) (lf 1867976)) (lf 132506789388457) (lf 3293461)) (node (node (lf 1026919682631049378) (lf 8265105209906579554348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 132506252353737) (lf 8707908115977032499214) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946281) (lf 3277149))) (node (node (node (lf 2617368583) (lf 1008900883859898412) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123072213014) (lf 8855473108646722584676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 114361826410556) (lf 139103053717661) (lf 139103053717661)) (lf 17114816731)) (node (node (lf 10268893331) (lf 9150359763266782461976) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021037) (lf 14899634270) (lf 139100906021037) (lf 139100906021037)) (lf 1876069) (lf 70926621089857)) (node (node (lf 86441664369572614550798358) (lf 9150593952646429409308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107132035271) (lf 8117414146134136815628) (lf 128107132035271) (lf 128107132035271)) (lf 1126030764565946594) (lf 3375401)) (node (node (lf 11342766245) (lf 7084387492795500675124) (lf 11342766245) (lf 11342766245)) (node (lf 761941) (lf 130852219371546) (lf 761941) (lf 761941)) (lf 141303419347177) (lf 3309935))) (node (node (node (lf 1384601) (lf 1116994971498381370) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 1112503466565697548) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 127557308317776) (lf 140202833862875) (lf 140202833862875)) (lf 139105067180253)) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 936857586157355078) (lf 1564735) (lf 1564735)) (lf 57731273482311) (lf 141304224686273)) (node (node (lf 53328528793625) (lf 9298167906335885885470) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794187) (lf 8781695091172493295628) (lf 1794187) (lf 1794187)) (lf 139104396091565) (lf 3506491)) (node (node (lf 33538124849165) (lf 8486457142587358347328) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120885333) (lf 12616957984) (lf 8120885333) (lf 8120885333)) (lf 2023603) (lf 3539325))) (node (node (node (lf 9887652997285959254020) (lf 1026937272601968724) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1531963) (lf 1112518859862933518) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 130857722298476) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 6241361947) (lf 9150341751067296202780) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 693631310576697356) (lf 17114325167) (lf 17114325167)) (lf 66528037642343) (lf 3383707)) (node (node (lf 55528894341157) (lf 8264925065921484406828) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 114358739402766) (lf 14966972615) (lf 14966972615)) (lf 110621361578709332299202606) (lf 3195211)) (node (node (lf 61026049810447) (lf 9298276011418640646208) (lf 61026049810447) (lf 61026049810447)) (node (lf 8255152219) (lf 1044957166320730144) (lf 8255152219) (lf 8255152219)) (lf 16980549845) (lf 1080947482781679640)))) (node (node (node (node (lf 1138823) (lf 109961767116830) (lf 1138823) (lf 1138823)) (node (lf 1466515) (lf 8855446079352376918102) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 14764703786) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1121531563521933496)) (node (node (lf 14161240211) (lf 1144052853146370172) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 12616958003) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474257) (lf 8707908158857985982556) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808609)) (node (node (lf 990895282651873420) (lf 8265006121918684200988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504854511682) (lf 1044912086343565324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1925227) (lf 3277083)) (node (node (lf 6912598055) (lf 8855446056262632734764) (lf 6912598055) (lf 6912598055)) (node (lf 1080987069898670280) (lf 936833390257373210) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 62129856913489) (lf 3211615))) (node (node (node (lf 1171591) (lf 837765197531136046) (lf 1171591) (lf 1171591)) (node (lf 1515671) (lf 9298276037806919712880) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 129754989428796) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 7084387477402337886232) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 16577790056) (lf 106115557073053) (lf 106115557073053)) (lf 130307497681061) (lf 141304359002361)) (node (node (lf 122606218076303) (lf 9150620974244193681436) (lf 122606218076303) (lf 122606218076303)) (node (lf 1712329) (lf 8707754992490189996044) (lf 1712329) (lf 1712329)) (lf 68727060930605) (lf 3309867)) (node (node (lf 32438747504683) (lf 7896071253637961613364) (lf 32438747504683) (lf 32438747504683)) (node (lf 134155184283858) (lf 8781587012478017601562) (lf 134155184283858) (lf 134155184283858)) (lf 1153054011731837160) (lf 3424627))) (node (node (node (lf 1138699) (lf 1008911878976176192) (lf 1138699) (lf 1138699)) (node (lf 4362543129) (lf 98415820406798) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 122060555403356) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 8855401009271242670104) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358271) (lf 1071971072536854608) (lf 8523358271) (lf 8523358271)) (lf 131407277777095) (lf 141303956119745)) (node (node (lf 53330676293661) (lf 1080973873006903336) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 8707556835206096961550) (lf 6376005711) (lf 6376005711)) (lf 1135039063399415980) (lf 3375425)) (node (node (lf 103915460010125) (lf 8855401031261475225664) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885273) (lf 14898937888) (lf 8120885273) (lf 8120885273)) (lf 1859763) (lf 3441023))) (node (node (node (lf 9961448981879698046982) (lf 1026943869671735392) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855787295844221082) (lf 1112497969947000858) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338081) (lf 8781695117560772362300) (lf 6510338081) (lf 6510338081)) (lf 141304358985951)) (node (node (lf 2214830093) (lf 7822194192156302082076) (lf 2214830093) (lf 2214830093)) (node (lf 70922862567457) (lf 8117261023746805940236) (lf 70922862567457) (lf 70922862567457)) (lf 62129454227497) (lf 3260685)) (node (node (lf 88255274414894044026257412) (lf 7896017206044386557996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972559) (lf 129751902421006) (lf 14966972559) (lf 14966972559)) (lf 132507192058031) (lf 3178833)) (node (node (lf 11142328850567594852390) (lf 1035945575461994582) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6376087579) (lf 11006197796) (lf 6376087579) (lf 6376087579)) (lf 16443416757) (lf 711654512359882780))))) (node (node (node (node (node (lf 90117) (lf 1008892087766876188) (lf 90117) (lf 90117)) (node (lf 130854635823270) (lf 1117015866312949856) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853203) (lf 120957285662756) (lf 14832853203) (lf 14832853203)) (lf 2089207)) (node (node (lf 13892837519) (lf 1135030260728823904) (lf 13892837519) (lf 13892837519)) (node (lf 35738222026805) (lf 135802974158880) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 8191345275000580702288) (lf 6510321697) (lf 6510321697)) (lf 9445881521099734106334)) (node (node (lf 51131384602653) (lf 6862999529118679597084) (lf 51131384602653) (lf 51131384602653)) (node (lf 140750441922748) (lf 9395503116) (lf 140750441922748) (lf 140750441922748)) (lf 132506789404901) (lf 3244303)) (node (node (lf 99517413531813) (lf 9297996777246626889772) (lf 99517413531813) (lf 99517413531813)) (node (lf 184724396580942) (lf 8707754993589701623822) (lf 184724396580942) (lf 184724396580942)) (lf 9372026984762366017742) (lf 3342673))) (node (node (node (lf 1335443) (lf 1080950781316562974) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 9150666042126304673878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 17180917802) (lf 139103322218715) (lf 139103322218715)) (lf 8389615675)) (node (node (lf 10182981046451145162756) (lf 8855139800492854706200) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 68723570810925) (lf 16577511494) (lf 68723570810925) (lf 68723570810925)) (lf 140752589652176) (lf 70926889590897)) (node (node (lf 18144022454287) (lf 1008916278163537948) (lf 18144022454287) (lf 18144022454287)) (node (lf 963883583378350214) (lf 114358605185036) (lf 963883583378350214) (lf 963883583378350214)) (lf 7449960491) (lf 3211553)) (node (node (lf 15503515811) (lf 1035937877135769646) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 103364428267546) (lf 14698602707) (lf 14698602707)) (lf 70926084153425) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1135002772938129454) (lf 11208351879) (lf 11208351879)) (node (lf 1564839) (lf 98415686189068) (lf 1564839) (lf 1564839)) (node (lf 69825364451415) (lf 122059079008326) (lf 69825364451415) (lf 69825364451415)) (lf 68727329366077)) (node (node (lf 1253401) (lf 9371810764144247308312) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 15972810803) (lf 139100905971869) (lf 139100905971869)) (lf 15638241445) (lf 141304358969537)) (node (node (lf 999903581552459926) (lf 9371720695450234617886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 647179) (lf 8191345237617185357836) (lf 647179) (lf 647179)) (lf 13429788193594314358828) (lf 3424565)) (node (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 11006148640) (lf 122609976631447) (lf 122609976631447)) (lf 2023669) (lf 3424633))) (node (node (node (lf 1155211) (lf 1144019867797536832) (lf 1155211) (lf 1155211)) (node (lf 16711622837) (lf 16577052686) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 127558247841886) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104127525053)) (node (node (lf 8043618172539877081226) (lf 8855473066865280729112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 78074720927756) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266394278) (lf 9482770506746634698944)) (node (node (lf 10625756967207516209176) (lf 8855464068462118993960) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5302181903) (lf 1152999578522615822) (lf 5302181903) (lf 5302181903)) (lf 62129856929839) (lf 3162439)) (node (node (lf 129754989961380) (lf 8855446067257749012544) (lf 129754989961380) (lf 129754989961380)) (node (lf 1549291054145634328) (lf 990895278289027104) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389566565) (lf 783709907374686232)))) (node (node (node (node (lf 90119) (lf 1134992877333479452) (lf 90119) (lf 90119)) (node (lf 434227) (lf 1117019164847833190) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 130852890460196) (lf 16846151899) (lf 16846151899)) (lf 8121131113)) (node (node (lf 1712269) (lf 1135032459752079460) (lf 1712269) (lf 1712269)) (node (lf 33539064504365) (lf 135804584968224) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 8707863116264642429008) (lf 8657838161) (lf 8657838161)) (lf 9408965512754617893054)) (node (node (lf 51131384569869) (lf 8264952078723155656732) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369674953) (lf 999876089398689804) (lf 15369674953) (lf 15369674953)) (lf 136905372803303) (lf 3195157)) (node (node (lf 810742502202319010) (lf 7896161321232462676012) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 184725470445649) (lf 8560289127390813863950) (lf 184725470445649) (lf 184725470445649)) (lf 9372026984762097385646) (lf 3178845))) (node (node (node (lf 303109) (lf 783718703467708456) (lf 303109) (lf 303109)) (node (lf 1098981675520925874) (lf 9298276029010826690656) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218709) (lf 1153030364848504874) (lf 139103322218709) (lf 139103322218709)) (lf 16980599003)) (node (node (lf 10182981059645553180676) (lf 7822194189957278826520) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 139101174472891) (lf 16577593424) (lf 139101174472891) (lf 139101174472891)) (lf 15369789603) (lf 70926889525313)) (node (node (lf 34636831121423) (lf 8265105201110486532124) (lf 34636831121423) (lf 34636831121423)) (node (lf 14027399367) (lf 129751768203276) (lf 14027399367) (lf 14027399367)) (lf 16846266603) (lf 3195173)) (node (node (lf 1384489) (lf 9298167915131978907694) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 122056126218266) (lf 1744981) (lf 1744981)) (lf 141303419363561) (lf 3309933))) (node (node (node (lf 1253511) (lf 1008908580441292858) (lf 1253511) (lf 1253511)) (node (lf 2023591) (lf 9396215820) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 140750776959046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768237)) (node (node (lf 1269787) (lf 1080973871933161496) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697948) (lf 17181335680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16443547813) (lf 141304224751857)) (node (node (lf 18144022470681) (lf 8265105202209998159902) (lf 18144022470681) (lf 18144022470681)) (node (lf 1925327) (lf 8707863078881247084556) (lf 1925327) (lf 1925327)) (lf 130307900350637) (lf 3424567)) (node (node (lf 33538124898317) (lf 9298023806540972556346) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108003719927611542) (lf 114354578341920) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007219) (lf 3375485))) (node (node (node (lf 1206980094170578948) (lf 136352864755832) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12416524441) (lf 1112511163281424398) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 129757942218856) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 33537319477275) (lf 900812294920142876) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325087) (lf 8707502790911056789516) (lf 12819325087) (lf 12819325087)) (lf 62129454243941) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 9150666016837537234984) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027448519) (lf 9529802766) (lf 14027448519) (lf 14027448519)) (lf 110621361578709332567834702) (lf 3293511)) (node (node (lf 1062952877763625100) (lf 9150666030031676768320) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794139) (lf 999913472794427424) (lf 1794139) (lf 1794139)) (lf 16712114389) (lf 963853892469833752)))) (node (node (node (node (lf 286739) (lf 783713205909569566) (lf 286739) (lf 286739)) (node (lf 1482931) (lf 9150548947436481200212) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 12616957994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315284712)) (node (node (lf 221203) (lf 1144046256076603504) (lf 221203) (lf 221203)) (node (lf 68723570860077) (lf 1466410) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212113) (lf 8560289170271767347292) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841377)) (node (node (lf 121508719730829) (lf 8264979100320919928860) (lf 121508719730829) (lf 121508719730829)) (node (lf 15302557896) (lf 90169349013516) (lf 15302557896) (lf 15302557896)) (lf 136904835899561) (lf 3326229)) (node (node (lf 1026919682631073957) (lf 9150548925446248644652) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15101206729) (lf 8781695092272004923406) (lf 15101206729) (lf 15101206729)) (lf 70926084202605) (lf 3293533))) (node (node (node (lf 4764852231) (lf 1026915282369413164) (lf 4764852231) (lf 4764852231)) (node (lf 1515699) (lf 9150621013826612281444) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 120958896275516) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114816699)) (node (node (lf 10671562903) (lf 7084360455804573614104) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138605) (lf 14899142750) (lf 106115557138605) (lf 106115557138605)) (lf 59930430971941) (lf 70926620958785)) (node (node (lf 86441664369572064459407374) (lf 9371954881531346681884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14027399367) (lf 7674737324360576057356) (lf 14027399367) (lf 14027399367)) (lf 1941613) (lf 3162411)) (node (node (lf 12416524453) (lf 8264979113515059462196) (lf 12416524453) (lf 12416524453)) (node (lf 958549) (lf 140747824168986) (lf 958549) (lf 958549)) (lf 132507057856721) (lf 3342703))) (node (node (node (lf 1646745) (lf 1135009370007896122) (lf 1646745) (lf 1646745)) (node (lf 4362543157) (lf 1112511163147206668) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 129756331606096) (lf 140202833862871) (lf 140202833862871)) (lf 139105067049149)) (node (node (lf 85232590957989897477251082) (lf 8855392002071987912728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 1112503470458011718) (lf 4362592315) (lf 4362592315)) (lf 61029942616135) (lf 141304224555201)) (node (node (lf 53330676293663) (lf 7896071247040891846696) (lf 53330676293663) (lf 53330676293663)) (node (lf 1925259) (lf 8781713105571002810380) (lf 1925259) (lf 1925259)) (lf 139104127590573) (lf 3195197)) (node (node (lf 59927477723173) (lf 8855392024062220468288) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167513) (lf 13288128544) (lf 5839167513) (lf 5839167513)) (lf 2056419) (lf 3359103))) (node (node (node (lf 11611119757) (lf 1008923973604081750) (lf 11611119757) (lf 11611119757)) (node (lf 33539064422427) (lf 1153019920428040206) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051105) (lf 140753327095916) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634747966)) (node (node (lf 33537051025421) (lf 6641602571436743295004) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 84671790792716) (lf 17114325151) (lf 17114325151)) (lf 62129454243881) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 6862999537914772619308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714439) (lf 120955809267726) (lf 16040714439) (lf 16040714439)) (lf 140203907735787) (lf 3260747)) (node (node (lf 61026049777679) (lf 9372062987713613070400) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869851) (lf 1062971565098647584) (lf 6241869851) (lf 6241869851)) (lf 16980549813) (lf 1116976279800709144)))) (node (node (node (node (lf 1204359) (lf 954849991749959710) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 9150593984532266614870) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 14898937898) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315186360)) (node (node (lf 945853788618670227) (lf 6346382606463792283672) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738221912093) (lf 12617932860) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942032) (lf 9445777921807710224476) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808577)) (node (node (lf 990895282651873420) (lf 8855301932278463594524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027664488512300269574) (lf 1062926485121482764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449976939) (lf 3326235)) (node (node (lf 11342766243) (lf 9150593961442522431532) (lf 11342766243) (lf 11342766243)) (node (lf 6107619411) (lf 990876586591125530) (lf 6107619411) (lf 6107619411)) (lf 70926084202577) (lf 3244383))) (node (node (node (lf 1237127) (lf 864786795295408174) (lf 1237127) (lf 1237127)) (node (lf 2023609) (lf 9372063014101892137072) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 130854501072956) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 14429642899) (lf 7896071238244798824472) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 15838576691) (lf 139101174472877) (lf 139101174472877)) (lf 15369789605) (lf 141304359002353)) (node (node (lf 122606218043535) (lf 9150666010240467468316) (lf 122606218043535) (lf 122606218043535)) (node (lf 1908937) (lf 8781541968785162420236) (lf 1908937) (lf 1908937)) (lf 13429788193594314408036) (lf 3326251)) (node (node (lf 90067113590792198824411146) (lf 8265006135112823734324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 8560280126788628873242) (lf 1761367) (lf 1761367)) (lf 1085498367919587536) (lf 3506547))) (node (node (node (lf 106507) (lf 1026926277485690944) (lf 106507) (lf 106507)) (node (lf 8120705081) (lf 135799215751182) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 127558113624156) (lf 140202699612319) (lf 140202699612319)) (lf 141304224653501)) (node (node (lf 6862900449933387776138) (lf 9150548914451132366872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 1112519963803762768) (lf 4228341791) (lf 4228341791)) (lf 128108608413863) (lf 141303419248833)) (node (node (lf 53330676293657) (lf 1117002670025932840) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449747535) (lf 738668406630514702) (lf 7449747535) (lf 7449747535)) (lf 1135037413930598572) (lf 3408193)) (node (node (lf 130304812884133) (lf 9150548936441364922432) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967253) (lf 15570108448) (lf 8120967253) (lf 8120967253)) (lf 1728691) (lf 3309953))) (node (node (node (lf 9961593097067773902854) (lf 1080987063388209163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1126004373065261234) (lf 417824) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329681) (lf 8707800060372300988486) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)) (node (node (lf 4093911069) (lf 7895981168451274506268) (lf 4093911069) (lf 4093911069)) (node (lf 11806492703664705601592) (lf 8191048000041778364428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66527500738601) (lf 3293453)) (node (node (lf 125905424130211) (lf 8264952087519248678956) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714383) (lf 130851414065166) (lf 16040714383) (lf 16040714383)) (lf 140203907735759) (lf 3211601)) (node (node (lf 11142328850567594819598) (lf 1117010368754810966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107586587) (lf 846766893926006820) (lf 6107586587) (lf 6107586587)) (lf 991351) (lf 774704907143184412))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 155653) (lf 155653)) (node (lf 130853629116558) (lf 1080989268317175908) (lf 130853629116558) (lf 130853629116558)) (node (lf 16846135515) (lf 122056797306916) (lf 16846135515) (lf 16846135515)) (lf 2023655)) (node (node (lf 7600842271574514024582) (lf 1144037459983581280) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738222026797) (lf 114361222430752) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 8781641085360360095824) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106302)) (node (node (lf 4093878285) (lf 7084360458003596869660) (lf 4093878285) (lf 4093878285)) (node (lf 140750441922744) (lf 846753699786391564) (lf 140750441922744) (lf 140750441922744)) (lf 136904835916005) (lf 3260687)) (node (node (lf 125905692598437) (lf 8265006130714777223212) (lf 125905692598437) (lf 125905692598437)) (node (lf 184725470322766) (lf 8781541969884674048014) (lf 184725470322766) (lf 184725470322766)) (lf 9372026984762366017710) (lf 3227993))) (node (node (node (lf 89070240874630) (lf 1116979578335592478) (lf 89070240874630) (lf 89070240874630)) (node (lf 103916265447589) (lf 9150666047623862812768) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890977949) (lf 1044938474622779434) (lf 123709890977949) (lf 123709890977949)) (lf 8523833403)) (node (node (lf 10182981059645553180690) (lf 8264898033328603856920) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 95507501207548606221221916) (lf 13959299123) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6778806307) (lf 70926889590881)) (node (node (lf 34636831121435) (lf 1035937875927810076) (lf 34636831121435) (lf 34636831121435)) (node (lf 1035941177416278150) (lf 120955675049996) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8255266859) (lf 3244321)) (node (node (lf 11745419399) (lf 1117002670428586030) (lf 11745419399) (lf 11745419399)) (node (lf 14430134419) (lf 108861986488346) (lf 14430134419) (lf 14430134419)) (lf 132507192107241) (lf 3309929))) (node (node (node (lf 13355835527) (lf 1144009972192886830) (lf 13355835527) (lf 13355835527)) (node (lf 1564823) (lf 135799081533452) (lf 1564823) (lf 1564823)) (node (lf 52232909938719) (lf 127556637229126) (lf 52232909938719) (lf 52232909938719)) (lf 68726792364093)) (node (node (lf 3825475609) (lf 954873082366558232) (lf 3825475609) (lf 3825475609)) (node (lf 139100905906333) (lf 15973376110) (lf 139100905906333) (lf 139100905906333)) (lf 16443613413) (lf 141304358904033)) (node (node (lf 999903581552459918) (lf 900818892124225566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876635) (lf 8560280119092047478796) (lf 876635) (lf 876635)) (lf 132507057873125) (lf 3522869)) (node (node (lf 33538124898341) (lf 9150666023434607001652) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609976533143) (lf 936838887815544864) (lf 122609976533143) (lf 122609976533143)) (lf 2056437) (lf 3449251))) (node (node (node (lf 1171595) (lf 123158725222496) (lf 1171595) (lf 1171595)) (node (lf 12953526441) (lf 891811142040076302) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 129757271130206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 9150666008041444212760) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8117206980551277395980) (lf 12953575583) (lf 12953575583)) (lf 9076843046387410583718) (lf 9482770504547611443392)) (node (node (lf 2885984291) (lf 9150611973642008690728) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 738668407033200654) (lf 7449862223) (lf 7449862223)) (lf 69826572574823) (lf 3211591)) (node (node (lf 129753983254668) (lf 9150593972437638709312) (lf 129753983254668) (lf 129753983254668)) (node (lf 12691900407449786155032) (lf 999902477677985824) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 8389566517) (lf 864774700667502616)))) (node (node (node (node (lf 155655) (lf 1144000076588236828) (lf 155655) (lf 155655)) (node (lf 483379) (lf 1117024662405972080) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 140748495257636) (lf 14967070875) (lf 14967070875)) (lf 8658034793)) (node (node (lf 13959807116) (lf 1144039659006836836) (lf 13959807116) (lf 13959807116)) (node (lf 33539064504349) (lf 90167939776548) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 8781650092559614853200) (lf 6510223393) (lf 6510223393)) (lf 2105473)) (node (node (lf 103914386186381) (lf 8855247889082935050268) (lf 103914386186381) (lf 103914386186381)) (node (lf 15302557896) (lf 1044912086343483404) (lf 15302557896) (lf 15302557896)) (lf 132506789404841) (lf 3227925)) (node (node (lf 1026915284316102818) (lf 8265096202707324796972) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15101206735) (lf 8707863079980758712334) (lf 15101206735) (lf 15101206735)) (lf 9372022478413690945710) (lf 3195229))) (node (node (node (lf 1105927) (lf 1008898684836642856) (lf 1105927) (lf 1105927)) (node (lf 1098979476296319140) (lf 9372063005305799114848) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 999913472794427434) (lf 123709890928797) (lf 123709890928797)) (lf 16980598971)) (node (node (lf 2080563219) (lf 7895981166252251250712) (lf 2080563219) (lf 2080563219)) (node (lf 103916399665309) (lf 14765416540) (lf 103916399665309) (lf 103916399665309)) (lf 15772475619) (lf 70926889394241)) (node (node (lf 52229017165839) (lf 9371909845535072895004) (lf 52229017165839) (lf 52229017165839)) (node (lf 15638012103) (lf 130851279847436) (lf 15638012103) (lf 15638012103)) (lf 16040943843) (lf 3227941)) (node (node (lf 57728185999397) (lf 9371954891426951331886) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241820755) (lf 127553684439066) (lf 6241820755) (lf 6241820755)) (lf 132507192074449) (lf 3342701))) (node (node (node (lf 1384583) (lf 1026922978950807610) (lf 1384583) (lf 1384583)) (node (lf 2023575) (lf 16577036300) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 120960238452816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768221)) (node (node (lf 32437673631771) (lf 1117002668952191000) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401632412) (lf 17180917879) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9003074085041039229092) (lf 141304224751809)) (node (node (lf 35736342749213) (lf 8855446048566051340318) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695883) (lf 8781650055176219508748) (lf 1695883) (lf 1695883)) (lf 139104396091621) (lf 3522871)) (node (node (lf 59927477723179) (lf 7896161332227578953792) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553853078) (lf 129749620178976) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023651) (lf 3391869))) (node (node (node (lf 1206988890263601156) (lf 138551888011388) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16711622825) (lf 1044933529370951694) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 130857453863016) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 51129505521691) (lf 8412471988117571960860) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325179) (lf 8781289767206029213708) (lf 17114325179) (lf 17114325179)) (lf 66527500755045) (lf 3326211)) (node (node (lf 1351717) (lf 900815594528817196) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 103363622961166) (lf 14966989007) (lf 14966989007)) (lf 110620845065368920025317422) (lf 3342663)) (node (node (lf 1433647) (lf 9298239982621621616704) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 1062963868517138464) (lf 6376104027) (lf 6376104027)) (lf 16712114357) (lf 1008889888743620632)))) (node (node (node (node (lf 548883) (lf 837756401438113822) (lf 548883) (lf 548883)) (node (lf 1532083) (lf 9150593983432754987092) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 13288128554) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 10403111059) (lf 1135043454868357240) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977645) (lf 2023466) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490653) (lf 8781650099156684619868) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 103364630364300) (lf 9297996768450533867548) (lf 103364630364300) (lf 103364630364300)) (node (lf 1867988) (lf 9395585036) (lf 1867988) (lf 1867988)) (lf 136905372803241) (lf 3162395)) (node (node (lf 3154452519) (lf 9371909854331165917228) (lf 3154452519) (lf 3154452519)) (node (lf 16174948553) (lf 10335027226) (lf 16174948553) (lf 16174948553)) (lf 62129856946257) (lf 3342685))) (node (node (node (lf 4764917767) (lf 1116987274916986924) (lf 4764917767) (lf 4764917767)) (node (lf 1564857) (lf 9150666049822886068324) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 122058407919676) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16846250171)) (node (node (lf 10268893319) (lf 900818891721572376) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138589) (lf 16577708126) (lf 106115557138589) (lf 106115557138589)) (lf 15638241507) (lf 70926084087873)) (node (node (lf 87421577519247) (lf 8486529180390187106332) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012103) (lf 8191246158425383026700) (lf 15638012103) (lf 15638012103)) (lf 68727060930667) (lf 3195179)) (node (node (lf 15637749925) (lf 9297996781644673400884) (lf 15637749925) (lf 15637749925)) (node (lf 14832804051) (lf 8117414153830718210074) (lf 14832804051) (lf 14832804051)) (lf 141303419347153) (lf 3359091))) (node (node (node (lf 1646761) (lf 109964048818240) (lf 1646761) (lf 1646761)) (node (lf 8120639541) (lf 1071933684510515212) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 130855843250256) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719069)) (node (node (lf 85232590957988797898440714) (lf 9150539907251877609496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592303) (lf 1112510067527876678) (lf 4362592303) (lf 4362592303)) (lf 57731273252903) (lf 141303956250849)) (node (node (lf 35736342732825) (lf 1026930677478359080) (lf 35736342732825) (lf 35736342732825)) (node (lf 128657491869834) (lf 84671925010446) (lf 128657491869834) (lf 128657491869834)) (lf 1135039063399416036) (lf 3326269)) (node (node (lf 59926403915789) (lf 8265105220901695832128) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 13959299104) (lf 8120967255) (lf 8120967255)) (lf 2056403) (lf 3383707))) (node (node (node (lf 94568470126730) (lf 1117010364661170262) (lf 94568470126730) (lf 94568470126730)) (node (lf 94905178124558541550665754) (lf 12013748250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 140753461313646) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634616894)) (node (node (lf 51129237069837) (lf 6862963500321660567580) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 6936669403027247153164) (lf 1581121) (lf 1581121)) (lf 66527500754985) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 7084360466799689891884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 122055320911886) (lf 13893165199) (lf 13893165199)) (lf 132507192090799) (lf 3293515)) (node (node (lf 61027123585039) (lf 9372081002112122585152) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376087635) (lf 1153043558988234784) (lf 6376087635) (lf 6376087635)) (lf 16443547861) (lf 1134990678310223896)))) (node (node (node (node (lf 1335431) (lf 963857191004717086) (lf 1335431) (lf 1335431)) (node (lf 4094107701) (lf 9298167937122211463254) (lf 4094107701) (lf 4094107701)) (node (lf 12839492374438441861148) (lf 15570108458) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2056315)) (node (node (lf 3557007385) (lf 7084252369413516525592) (lf 3557007385) (lf 3557007385)) (node (lf 68723839311917) (lf 12617441340) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095056) (lf 8707908159957497610334) (lf 123709958095056) (lf 123709958095056)) (lf 70927023743073)) (node (node (lf 120958896808076) (lf 9150449837458353291292) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736546106338197510) (lf 1071933684510441484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315742819) (lf 3440927)) (node (node (lf 11342766215) (lf 9371954890327439704108) (lf 11342766215) (lf 11342766215)) (node (lf 14430150867) (lf 90170288537626) (lf 14430150867) (lf 14430150867)) (lf 70926084186217) (lf 3277151))) (node (node (node (lf 1368199) (lf 1008901983371526190) (lf 1368199) (lf 1368199)) (node (lf 1564851) (lf 9372081028500401651824) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 140750105870396) (lf 69825498701911) (lf 69825498701911)) (lf 70926889492573)) (node (node (lf 10671546503) (lf 8265006119719660945432) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 15839158380) (lf 139101174472861) (lf 139101174472861)) (lf 15906709733) (lf 141304359002337)) (node (node (lf 122608365592719) (lf 9372062967922403770396) (lf 122608365592719) (lf 122608365592719)) (node (lf 15638077641) (lf 8117504218126684389388) (lf 15638077641) (lf 15638077641)) (lf 13429734148749317144620) (lf 3440943)) (node (node (lf 90068884478223274941366282) (lf 9298023803242437673012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376054855) (lf 8707863086577828479002) (lf 6376054855) (lf 6376054855)) (lf 1153054011731804368) (lf 3539315))) (node (node (node (lf 122891) (lf 1080969473014235200) (lf 122891) (lf 122891)) (node (lf 12953526453) (lf 9529876494) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 129757136912476) (lf 140202699579551) (lf 140202699579551)) (lf 141304224522429)) (node (node (lf 8043492070650799079562) (lf 9298122867041077215256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341871) (lf 1112518865231642718) (lf 8523341871) (lf 8523341871)) (lf 131407143526599) (lf 9482770506747171700960)) (node (node (lf 10625612834976808796184) (lf 8486466136592473571368) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5436465167) (lf 9529720846) (lf 5436465167) (lf 5436465167)) (lf 1135039063399366828) (lf 3440961)) (node (node (lf 130303739076749) (lf 9298122889031309770816) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510256153) (lf 15838576672) (lf 6510256153) (lf 6510256153)) (lf 9224480056518695862450) (lf 702645114081869848))) (node (node (node (lf 9961593105863866925062) (lf 1080987065200279648) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1126003273486450842) (lf 1466400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332689952801) (lf 8781587036667273412678) (lf 53332689952801) (lf 53332689952801)) (lf 141304358756543)) (node (node (lf 6241394717) (lf 8264916049926136627228) (lf 6241394717) (lf 6241394717)) (node (lf 96718788228421268288241696) (lf 8781343810401557757964) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66528037642281) (lf 3326221)) (node (node (lf 99517413499043) (lf 9297969755648862617644) (lf 99517413499043) (lf 99517413499043)) (node (lf 8781650092566125265038) (lf 140747018862606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735727) (lf 3244369)) (node (node (lf 131403384938639) (lf 1135024767264325718) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255135771) (lf 103365099356196) (lf 8255135771) (lf 8255135771)) (lf 1040503) (lf 783712106397941788))))) (node (node (node (node (node (lf 286725) (lf 1080949681804935196) (lf 286725) (lf 286725)) (node (lf 130854635823246) (lf 1117018065336205412) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832853147) (lf 127554355527716) (lf 14832853147) (lf 14832853147)) (lf 2023639)) (node (node (lf 1171597) (lf 1080989264223535204) (lf 1171597) (lf 1171597)) (node (lf 35738222026781) (lf 135803645329440) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 9445723872015111913552) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099733975230)) (node (node (lf 6241361933) (lf 900818891990007836) (lf 6241361933) (lf 6241361933)) (node (lf 140750441906360) (lf 936825693675978764) (lf 140750441906360) (lf 140750441906360)) (lf 128108608659657) (lf 3326223)) (node (node (lf 125906229469349) (lf 9298023798844391161900) (lf 125906229469349) (lf 125906229469349)) (node (lf 1513271053890756686) (lf 8560280120191559106574) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8855513644349823500462) (lf 3277145))) (node (node (node (lf 106501) (lf 1134993976845107230) (lf 106501) (lf 106501)) (node (lf 846777897163571364) (lf 9298240000213807661152) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 121510733455517) (lf 936857579513495594) (lf 121510733455517) (lf 121510733455517)) (lf 17114833147)) (node (node (lf 10182981059645284696068) (lf 8855193843688383250456) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 95509714830349899516968988) (lf 13960110160) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15504023779) (lf 70926889590849)) (node (node (lf 52229017165851) (lf 1080973872201596956) (lf 52229017165851) (lf 52229017165851)) (node (lf 1035945575462789254) (lf 122055186694156) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040960235) (lf 3277089)) (node (node (lf 15503581351) (lf 8855446057362144362542) (lf 15503581351) (lf 15503581351)) (node (lf 14698569875) (lf 114359544709146) (lf 14698569875) (lf 14698569875)) (lf 141303419363565) (lf 3195245))) (node (node (node (lf 13355901063) (lf 1008905281906409524) (lf 13355901063) (lf 13355901063)) (node (lf 2023615) (lf 135799081615372) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 129755660517446) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419772)) (node (node (lf 270361) (lf 963880281621315608) (lf 270361) (lf 270361)) (node (lf 7084401006900703232156) (lf 16577839214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 134706081079461) (lf 141304358904001)) (node (node (lf 999903581552427150) (lf 963880282023968798) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12175328519692063621130) (lf 8707854071681992327180) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104396091627) (lf 3359031)) (node (node (lf 24741897609229) (lf 7896071256936496496698) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951430) (lf 1062939679260966944) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007267) (lf 3187075))) (node (node (node (lf 1269899) (lf 125357748478052) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1112497969141694478) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 130856782774366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 2214830107) (lf 900806797361922076) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 8190993956846249820172) (lf 17114341567) (lf 17114341567)) (lf 9076870068535266164902) (lf 9482761497348356702400)) (node (node (lf 11208532131) (lf 8855473075661373751336) (lf 11208532131) (lf 11208532131)) (node (lf 6375989263) (lf 90169483231246) (lf 6375989263) (lf 6375989263)) (lf 69826572574767) (lf 3227975)) (node (node (lf 129754989961356) (lf 9298167925027583557696) (lf 129754989961356) (lf 129754989961356)) (node (lf 1549304248956272664) (lf 936857579513495584) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980582645) (lf 109961364463640)))) (node (node (node (node (lf 286727) (lf 756691608145297438) (lf 286727) (lf 286727)) (node (lf 417827) (lf 8265105231896812109908) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 7305757420083579682852) (lf 14698569883) (lf 14698569883)) (lf 8121032761)) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 12013830180) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838113) (lf 9445732879214366670928) (lf 8657838113) (lf 8657838113)) (lf 70927023841401)) (node (node (lf 121506572230797) (lf 9297969746852769595420) (lf 121506572230797) (lf 121506572230797)) (node (lf 1736904) (lf 1062926485121400844) (lf 1736904) (lf 1736904)) (lf 136905372803301) (lf 3277077)) (node (node (lf 1026919682362613922) (lf 9150539918246993887276) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 16174948559) (lf 8781650056275731136526) (lf 16174948559) (lf 16174948559)) (lf 1974385) (lf 3244381))) (node (node (node (lf 1543626759) (lf 1026913083346157608) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 9372081019704308629600) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218653) (lf 108864268189756) (lf 139103322218653) (lf 139103322218653)) (lf 17114816747)) (node (node (lf 5838725143) (lf 8264916047727113371672) (lf 5838725143) (lf 5838725143)) (node (lf 103916399599773) (lf 14898937907) (lf 103916399599773) (lf 103916399599773)) (lf 15504007331) (lf 70926621089889)) (node (node (lf 52228882915343) (lf 8855446047466539712540) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646791) (lf 140746884644876) (lf 1646791) (lf 1646791)) (lf 16846282987) (lf 3309861)) (node (node (lf 1333122668064743462) (lf 8855473078959908634670) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7852499029) (lf 129752707727386) (lf 7852499029) (lf 7852499029)) (lf 141303419363537) (lf 3285391))) (node (node (node (lf 1646727) (lf 1080966174479351866) (lf 1646727) (lf 1646727)) (node (lf 9076653869361316282518) (lf 1112497969007476748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 122059750096976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768189)) (node (node (lf 85231410240267290920763402) (lf 7896161310237346398232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9298010295745849426076) (lf 17181892736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1892455) (lf 141304224686305)) (node (node (lf 35736342749209) (lf 9150593953745941037086) (lf 35736342749209) (lf 35736342749209)) (node (lf 1925339) (lf 9445732841830971326476) (lf 1925339) (lf 1925339)) (lf 132507057823917) (lf 3391803)) (node (node (lf 59926403964941) (lf 8265096213702441074752) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510272597) (lf 140746078634016) (lf 6510272597) (lf 6510272597)) (lf 2023635) (lf 3416479))) (node (node (node (lf 1206988891270258698) (lf 1008922874092453972) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16711622809) (lf 1112516660839645198) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 140753058660456) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 1946378253) (lf 8486258964412544385052) (lf 1946378253) (lf 1946378253)) (node (lf 12819226783) (lf 9445372553860781031436) (lf 12819226783) (lf 12819226783)) (lf 57731273498665) (lf 3547567)) (node (node (lf 29140078370853) (lf 7895990184446622285868) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730831) (lf 108861181181966) (lf 16040730831) (lf 16040730831)) (lf 110621361578709332567638062) (lf 3162443)) (node (node (lf 25841409253391) (lf 9372026958916594040896) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869907) (lf 999920069864292384) (lf 6241869907) (lf 6241869907)) (lf 16980549861) (lf 1026904287253135384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864777999202385950) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9150666041026793046100) (lf 1466531) (lf 1466531)) (node (lf 68725718605853) (lf 13959299114) (lf 68725718605853) (lf 68725718605853)) (lf 1153058410315284664)) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 135803645329450) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490641) (lf 9445732885811436437596) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808625)) (node (node (lf 120956816408716) (lf 7896071240443822080028) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 891789696731267084) (lf 1630279) (lf 1630279)) (lf 9150666052578913616040) (lf 3195163)) (node (node (lf 3154436131) (lf 8486511174787770613804) (lf 3154436131) (lf 3154436131)) (node (lf 16175079633) (lf 846761396367786010) (lf 16175079633) (lf 16175079633)) (lf 70926084202601) (lf 3162463))) (node (node (node (lf 4765048839) (lf 1135001673426501676) (lf 4765048839) (lf 4765048839)) (node (lf 1515687) (lf 9150666050922397696102) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 127555966140476) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16846119099)) (node (node (lf 14429659287) (lf 7896017195049270280216) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 15570722920) (lf 139101174472885) (lf 139101174472885)) (lf 15906676963) (lf 116061638510497148122693696)) (node (node (lf 105014032031887) (lf 9150611967044938924060) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638077641) (lf 8560181039900245147660) (lf 15638077641) (lf 15638077641)) (lf 68726792478765) (lf 3244331)) (node (node (lf 1044936279962468516) (lf 900825490670485556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16443482325) (lf 9445624763136495632410) (lf 16443482325) (lf 16443482325)) (lf 141303419314385) (lf 3391859))) (node (node (node (lf 109962438312070) (lf 963875882702389312) (lf 109962438312070) (lf 109962438312070)) (node (lf 4362543145) (lf 1071933685114978316) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 140751448047696) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719037)) (node (node (lf 87421711769747) (lf 8265105198911463276568) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592287) (lf 1112518864292118608) (lf 4362592287) (lf 4362592287)) (lf 128108608643271) (lf 141303956250817)) (node (node (lf 53328528777241) (lf 1035937876733116456) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436465223) (lf 8559982882616152113166) (lf 5436465223) (lf 5436465223)) (lf 1080994218402152620) (lf 3350935)) (node (node (lf 59927477723149) (lf 8486466149786613104704) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 14764703776) (lf 6510272537) (lf 6510272537)) (lf 1859795) (lf 3408255))) (node (node (node (lf 1171471) (lf 1135024763170685014) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 16577151002) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 8560181066288524214332) (lf 8657838175) (lf 8657838175)) (lf 141304358985967)) (node (node (lf 51131384569883) (lf 7084324429206577840156) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222010401) (lf 7674539165976971395084) (lf 35738222010401) (lf 35738222010401)) (lf 66528037642341) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 900818893063749676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040845519) (lf 127552879132686) (lf 16040845519) (lf 16040845519)) (lf 140203907735783) (lf 3342667)) (node (node (lf 11142112669538808283150) (lf 1008923977697722454) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8255168603) (lf 1153051255569743904) (lf 8255168603) (lf 8255168603)) (lf 16443547829) (lf 1143997877564981272)))) (node (node (node (node (lf 1204363) (lf 1008893187278503966) (lf 1204363) (lf 1204363)) (node (lf 3825639461) (lf 8855473100950141190230) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441811996) (lf 15838576682) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523849851)) (node (node (lf 5704687641) (lf 900805697581842456) (lf 5704687641) (lf 5704687641)) (node (lf 68723839311901) (lf 16577429564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 8781713150650979549278) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023743041)) (node (node (lf 1302559) (lf 9298023790048298139676) (lf 1302559) (lf 1302559)) (node (lf 127008023044231) (lf 103363488743436) (lf 127008023044231) (lf 127008023044231)) (lf 8255283307) (lf 3490079)) (node (node (lf 15503532199) (lf 1008916279371497518) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 10335109146) (lf 14698586323) (lf 14698586323)) (lf 62129722695761) (lf 3318163))) (node (node (node (lf 1630343) (lf 1026916381881040942) (lf 1630343) (lf 1630343)) (node (lf 1466535) (lf 9372081032898448162936) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 114362497499206) (lf 53332690001951) (lf 53332690001951)) (lf 70926889492541)) (node (node (lf 14429708439) (lf 8855301930079440338968) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 15838666860) (lf 103915996946589) (lf 103915996946589)) (lf 130307766132901) (lf 141304359002305)) (node (node (lf 855771350710796430) (lf 7895981169550786134046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 745551) (lf 8191291194421656813580) (lf 745551) (lf 745551)) (lf 13429788193594314407980) (lf 3375413)) (node (node (lf 90068884532267570048622602) (lf 963880283500363828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839052823) (lf 8781650062872800903194) (lf 5839052823) (lf 5839052823)) (lf 1153054011597586640) (lf 3252619))) (node (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 12416622761) (lf 12013649934) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 130856648556636) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527069)) (node (node (lf 8043618172539944263818) (lf 8412724187497681911832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 5682236762817187397644) (lf 8523341855) (lf 8523341855)) (lf 131407143297191) (lf 9482770506747171700928)) (node (node (lf 10625756950164884652056) (lf 9150548923247225389096) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6375989319) (lf 846754799298019342) (lf 6375989319) (lf 6375989319)) (lf 1957999) (lf 3522881)) (node (node (lf 130304812884109) (lf 9371909865326282195008) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120868889) (lf 15972810784) (lf 8120868889) (lf 8120868889)) (lf 8389599349) (lf 711652313336627224))) (node (node (node (lf 9961593105864873598986) (lf 1080987063388209219) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1126004372998078618) (lf 974880) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 8781650087062056714310) (lf 6510321745) (lf 6510321745)) (lf 140204578824415)) (node (node (lf 33537319477261) (lf 9150359765465805717532) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115624304824) (lf 738667307118886924) (lf 106115624304824) (lf 106115624304824)) (lf 13282196226605860044900) (lf 3162383)) (node (node (lf 125905692565667) (lf 7084387488397454164012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 8560136005003482988558) (lf 1712209) (lf 1712209)) (lf 140203773485231) (lf 3260753)) (node (node (lf 131404458745999) (lf 1144031966519083094) (lf 131404458745999) (lf 131404458745999)) (node (lf 104576584825608357357961242) (lf 108862657576996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 974935) (lf 864776899690758172))))))
set_option maxRecDepth 524288 in
private def p24193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51630b886280b301640a244538de61f1c38a80798126034202cc067176601945be805918c201e4031808d09260e4c168c141103101e60918be080b3019c5d983f300c62cbc07a806516fa01645f0808d02460b443e4870100f20004006883a80f30e4c0328b7d00b200641a6807b00f20d8c1b381ed189631a469c845306450b461f980f50dea1c5c035800501a105160a2806516fa308c0338bb300c62cbc1a68be1024603a440f87f9011a34ec40b815b0fbe014c1cc8d3505a2204c0f88c749a6b019c5d9806516fa048c10285791a6934ee18182b90552204440a81b9102634761718d1c91b70b941828239027d20ee035883981a220ae65786f28ffb02fc0c3c39d079505160338bb300c62cbc0778145023e019c031806517c202340c38c7505a20bbc1008249027d0b4646d82d10aee34d2168c06516fa0d4c02c834d0b0e0e64267833318960c241b18033063a01ec15ec7670f7e1c0a0c3c06300ca2f845be8c23165e0164010855f06d207c4102807f107a1ff438087c90dea34ec0e181c70396303461e82bd058620ec0c5815b00a21f8a0a2c06516fa2b34611806717660d44031834d030e05145f08141011a10ec22f80bf027e0b4417582e505de236c63a81f1108a20e4421883d1076187c33a827302b61f4c3f187d500a21d64415825705f5236e6118063165e0d4c02c834d0b12163c1ca85a918e6073c29088da9a7301945be8c2300c62cbc1a98059069a0d041b18369189631d419985890b1e16a463981cf11b701bc37d879f0f5614f437fc4b10621061e0338bb300c62cbc1a880e51a7105160a4806516fa00641a6814506c60d746258c5706660c8a0a2c149023e061c3e386f30289061e0328b7d00c6016400c834d0dfe01ec0198c4b06460ccc046414580c62cbc0338c2300ca0bcc0a4874506a6008400c834d028a04fc046823911b60c1469d81c3039e071c0e58c73181a30f42ad855905920e540c380569a77018c597805900dd34e621b80f518c134de3cb87c70ef134d60318b2f00ce2ecc074806516fa308c02c8019069a02341ca85a9064a31cc62581cf06c600cc0378cb300f51d0e3e287429a67018c032808d072e0144440815b0fe534c60a987de9a37053c0ad881e95c3220c0ad87f4901b019c032806316162bc40978ae09013202434b880c9a2f180413685e70a2a185268ac2f10b0d33f667e887d111e1acc42e4cfd99fa345435788589a2b1ac4359887c99b3018c68a486399b2345c431474585da346a377c6ef0e8934be30186270d05343603380631a1a349e03380631a4d34b61cb808c9a5710b408b4d29885e340a693c0f901ce03f457c4d2584260adc12e85f30455340e03380631a05348e40b86b11045348669086a70d462172690c8910d62218268fc14f08b2209a68ec065060a08dc100445980ce019422c81409a37019c442c2150c6609fa431c8630d66221268cc151102d08be109822e9a2f1a6434d885884f3019c10a82789a2b15440f34d138e821f02352c6a511061a9c42c46a58d4a1acc4304d1181660bcc09f4141828209140a24d0d9a1a041c0788af082930bcc0a44d0f8be6199a686c06700c62c240778b9a9a170b9c182427985c209e20a4c06700ca02fc0a447b58c0217b413186148de31bc43da85c09a13129c2724d078eb61d063e787409a0b18cc34347478de21d1c1184d03857a0462680c5f7045933fe0338063022d33f642f86b51101117622e86ab0d22218a22ec8610d3e22620a4c45d029108a61098228845b084c1164cfb80c600840c7818d0582079a67ac06319ea33e667c8c1f03aa2c5267cc1c703922caa67bc1d7182533d60318cf398122c4c678c1cf17f11ab63568894840f189c3424205840a090c10343db91620f6c45541a982ce06a2387c7af0e1d19b620380dc844f084c11346698cda1714334427d842a18b413e4cef8c0e02dc1ce83c891c318042f488e099db174c2664ceb842a09e2672c60119c933a62f8866a997b08c465e875899ab180466a4ce78c0a068c25784e2860f17142ea83b886070c1c11a830299cb09b4671c5eb0c3133864f48a290d6228b251cc9eb14721a5451d47a58d920b9c34346eb8dd61e92180c2430601337e134861a83f707ec66ec2310e7a1f143a54cdb8c0209b430d4cd9912e2204350885e99a7334c122868899a7180c1e485d50d05139e0cf84e691c309b430c48db816602c423083510049235666988d511b60f3c4704cd784de186a66ac26f0c31334e46788d707a22342467c3d507b6233a668c1a7094e138a667c5e90c2506f603081bc8e671f1c3994ccd8df21e463d787909997149c665816b09ca13242c183150aaa18c42f8839f0bb9332e0d181a10b0d1ce637587389993149c1aa472f8f3e1cba663c4090bb91cd63e48734995732ac39a4cc5881a0d520bac02902ea01b602d806c998709b4660c5e70c2d01f602e807c84d709ac0db4cbf84ce0c123dbc7cf0f6d1d8e3e387628e7f08c439f8cbd8faa1d1a65dc01d197313641924cb78e661f1c3794cb5806601f2659c6f319631f1c37f4caf8f8e1c52656c71719571f243804ca98f561e7c37d417582ea1cb637b87bf0e59329e259853c92d70dec042496982f60092275c4eb146e13e44b444eb89d613bc4b54ca5833e138a651c0b707913286129828305f5) (q (ReplayFast.packedGroup 6 0x99402b4459828a019c03281410fc509660a2888300ca018c046814904b2052c3fa815107ae209c42e887684b30e544364149828a09640a487e10c35054e3e487a6829305240a985df04b2116402c806500c61b0c372808d072a219442a815306a2019c032814102920d3412c845f017e177c0ad80c90fcd1b0e0a481530bbe096422c805906a2019c0328141069a117c30386cb0bce186422ec063069a0194046833d07311166346833110c509660a985df00ce01940a08149028a018c12c808d056a125c02c845906621174449869b111d117634f86c288b3117444843318c02330214fc0b30bbe032212cc06500c61d7c04641538292019c031815304b20cc402c814506a20d3414f814f1a8a11a4303845911321fdc15a818b11261b0e358889688b3181c34d869f056a1fc4448818b111d0a7e414869f053d09660a9805902920d441a684651a8a207c40b86a11051054e0a48351069a1d643f284651a8a351c0a58395103105260a2825902a605243f286bd0f8621820a4c1531a8e0964301814508b2177c0a4861b0d721b14361885907c2217a362c7ed10ea1faa361c15b0d85186e570886082a7351c0a98603069a016436284590bbe33f41cc833d0c351b1612c87e51a8e05141c988550d8a1f0e68f87f48d8b351c12c87e5072621543e1805902a6180c3628d2319862092362c06700c6053c0a68d450fba124c08b425980c60194046825908b2051436286bd092e1f8e6a288268d8b051436287e180a621b2362c0590c06062c36281530fc2014c43547e18d62014c43446c584b2116403380630663205c6a28d470926349c08b87fe84b3054c0318065029602320a9c14500ce019412c86bb0d8a2184441815315c2344441342598c060514031801900ca016412c82b50fca177c0a4808d072a015c1988ae11a2e34cc35987ed0d87215c4394331891e216212cc259056b018c0328d2c84b3016424782b4831709bc660414584b205140c582b580a621920a5c34d0295062e0b781451a8e096431d835100ce00641a68065031605042ef80b3027e091c121867d05ca0cc422f418b831605140298818831709641a8834d1a8a119412c814502a6351c0c5805310a9062e1a686c70297014c1cc41459a8e09641a68065028a1fa40a487e50296062c36188030d8e08141cc833d00aa0ad40a887e30fe61fc441187e09007051412c87e902921f940c586c3029619ec6a282b591b61f7a0c5c14b02df123c02c414b828a09643f481490fca0b9c3a28d4700421fb4425881f1a8a052c401818b0cf60c0c68e816e831701943a2884b05ce0084102883d060605be18282b9056a09940c588311076211c416816f17f120f60328205107a0d3436386c3073221f4440833d00aa20b4411c4fd183a2ddc0f88c6c8fd309640a288230fd221cc3f685df0c06351c42bc3d907a621944408cdf10dd1fa60a288230bbe180c6a388570fd60f541e787f30fce1fa466fc33d19c521d61ea87f290af05140ad848f07c20f5c02c88750d86215a411c25906a20d342308822828b09641a88067069a01940a2845f0282208e6a2881d103e0f5c3ef4145828a208c6a382590c760d441a6860710ba11946a2881f0fbe337c1cc86dd067a33fe19982690c3217241e34cdf8dae236e1f0882490bb019c03282e5017e04fa0a2cd4704b218ec1a8806700320d3403287e50282177c22f8607017e04fc121814506631b8437185af0b6e18642e485c70796138c1ca8324828b181c00c834d00b2218c0a2861b0b920f2c19883250a160e623f2c7e510b2346c3f647e590ba34c43f2485d82b63462411c25906a20d3402c82d908ca351440f869310511f5617386c706090e4605980c884b3018c032808d072209643afc39310a90e461c88d450ebe016431d835300c60c0c3ea8305048e0b9c17088231a72128c1cb87c311b6217430b8cdf0bd217b40da8cff0aaa079416748db8d1e1a8c449485d912e1a4444748238ebe1f54407c305048a03223eac06300ca02343e9c26504ce1f0e00c839300ad0e463af80590722096440b8d47072e208c34886a310522094173826906091d7e1c887599a8e125c6a28393103109d60808ba8841b083413a439180ce018c03281411a86019422c82590c76018c02c82d908ba2174046839110a9177e0338065047208d409f42d980ce019446d425980c6019412c80590d561a5416c84591a5a224a16cc25900b21aac6a0829f8ebe351a12ccd411a6a019c03180650d1a351c24b814105b2177c414875904b20bec140829f02321fe212cc06700ca125c0a0825704b2203c02887de8eb3187c2fe806700ca125c0a082d90d1a1d643ea87d30ce6157c10288130ace1d7e41183911031177e16c868d00c61d1436286c1102a208c4128623051217ec12d85df05f61d743af87c50ec21f0c3e886110c8e13f427b85330a72203c4108811030a079216cc2d305b220543a288289a83018c0328d451a82350e24b808c9a0f341c17d4d41829a34d4033806300b21aac2518397022e201a69ac06300ca34d46a08d451a8e12646a14d4780c601940464d4580ce01946a28bab02462dd26a2c06700ca049c0968b549a8701643558823072e12826a0c06700c6019469a81409a7f1a9442f4d3d87f204bc0684d3980c6019469ac493011920ee41e81b91061) (ReplayFast.packedGroup 6 0xc2418e40d180be034203fc05d00fd088e105822281030174040407b80ba01ea18dc30906351e7e1698ca080d7016c035406f80b601ba038c05b00e118b610a862c8ee30ddc3fb47578f8a1dc2118c7c50461005e3ab80168eab1d5c3aa473b8eae1cea38dc7570e351c4e3ab87128e0f1d5c383476f8f921dba395c7c90e550ffe3d183fe8f2f1f3c3e6474f8f9e1d3a3c4c79f0fb51e1e3d787868f0b1efc3c247678f7e1d9a376c7c70dd91ba63e386e88eeb1f1c3cb45c18f7a17023b9c7bb0b811dc63dc85c087ff1e241ff43478ee60d1a3b7c771068d1d2e3ba83468ddb1dbc1a342318e9608c200bc6ed002d1ba63748016922f019c032814091c30d8c02e8cb4831718040c546ad874a1ab246dc6051a111e9630187a48cdb019c33648b38c02335a44cc601199d225e3028cd089cf181427340df80ce037a06dc06701b5038603380e081c7019c071489580ca25aa042c06501091a0e301868284ff085413f468b8c061a2a342c6030d09037603380dc80eb018c03a46198c02186230ac6010c29184e30086128d13180c344409b8432026a115c2130455139630284e489c3181427048938c0a3292271c60509c505ae10b816a91230dcc65d47198c0e328a1e3c607078d0f2630383c8879b181c1e645d18ba21c62289c51311c11e763d7879c9073016c0778093107201c2447c3b71107132c18a488186e60d52421c405108521f61de834706361dc43e487648f631e7c3d84877896a13042ee487580b614840e786c490e719c42b7486f807600f4127486d8a3615ba27fc4d309fd21a63068a028dfb1bf43ab8783070921960ea81cf17f519962f786648f6f191420e4749846217043db874890c304d41274843880617723eec7dd0a811d863b080ff10851d8658380f317311d3611887610e991c5e3e4871690bf217c5828af501da2cc242fc85f01d204045da485f97c603d45cb46f58f921bd242cc6310d0d215e322853e90ab08d4101485390a603fc075810315f1214e429810b01ee2bc2429cb0901e62e6a425c39d0bb9211e00e818c8e3f1e8c38f484587b2245a421c0eb15ed2106258853c907b0ec420d483b883620de3c6877a8f4f1e9c3e4877a8d931bf43ab87830d911c2e3e4870a90630cdc40a482d848a0bfa411c823086520a61db83b51021209e393816290470edc40fc3b510251ff630387fc903b031c051481b8b5a0e621e5c45f0c0e02fc1e5470d8f7e1c3240bc8b3051e22e213dc21504f520562db83988e2b1c543e387208e531d5c394481390220d520c3c607030d2046297852d0bb91ffe03287fe901f19ec2c4462d8c5a09ea3a9c7c90ea5202e13382fe901311c420e43438eae1bf203cc343067e01e2393c7af0e4d1e363e4878c900f181c1e54803891a0e2a3f4c7a70f921fa23ffc03901091fde200867b0fed1fe620087f7892a11923fac49107151fce081841c8fe3130c18847ed8a7e1e9c3e4877b09160e2a3f5c6fd0eae1e0c1c547e98ef60e2a3f3c6070c0611a23f1c6070c06117a38cc23f0bb2138a229c0e908a61b9232bc7af0e31193e32786570bb91f8601f832f06491f7e100858c8fbb119c3c947d58432085c01247d3995214fa3e1c47f091a2fba3d5c63b0a7d1dde373857d0dc11d7e3c1879507060cfc20d47598eb21d7c23a847f192d1d7e3ac8c8708da323a3acc4770916120464146e580b6009c07c806a8d93121c1c546c5804e01c4654853c88cf1e7c3d5446388ce0d2423146c386960d3c230457b8af615cc1aa46ad81760f22352c60305da3412343c6030d0d185e10982610455177e690885f112a1aac447417582ca05d222ecd3f0d4a1ab44404459960603d45eb4393828a018c58180ef028a019c5ca42d98eee0d1a168c06d05570e0c12cc6fd0eae1e0a103c6010c2d06e60838ba882af055c0318065011a06e417386c90fa60c120dcc157056a0194031808d028a2d745e48067172a0d4c1a681b9025e2f6424b80591a3a16245ef81f1108a210c348884083730194031808d02ae05145e48067172a2c0c0dc8493092e2f5c16c8d3b01ea1fe20dcc06500c602340ab839300ce0b420abc145150201945ae8bc900ce2e54031808d02ae186c0a08bd9025e209c40f88290d2610f402c881d037216bc1028bdf03e2204a0dcc61b00c60194046834d08ba0e6467f86dc82af018c032808d069a055c0b7c3390731055e0318065011a00641ca85de8293099c40741458292018c032808d028a055c69482b50da601640b78d4509261f4c69383050662201c173880882df05140a481570da60c0c15582bb1a3a0b64694806700c61fe44098811102a06e458a80e9173d055e0a2814900ce019410381411a8a207c0ab86d102dd055e03380650292051410381411a8a207c031808d02961f7c0ab87f91a0610c41ee881a840f018c032808d069a096422e83990666186c30182e70d7e1164103461b86a20d34232885d08bd11661a98351069a180c173867b060a0b6468e8239046e11842c383cb0bae139212cc06300ca02341a88019069a1b441ca82d90bbe11920a2c259028a11640328063011a05241a9834d056a125c68e87d31a1616220a2c45900ca018c0468149028a08144218259056a125c24988910606349c3e9880b060a0ae415482e7106e214c44c81b90ace30822efc7d504ce))) (q (ReplayFast.packedGroup 6 0x2d605a80b1004938f61ae807c8f9332bc65883670f91286e32b877e942b169c7034a1381760092466c6f900e123262fc822c90cb075c43243d79872074460443d594260f5c46483d511990f5e1ec83d71405284e4fb88c707c227ea507c35d00fd282e23a838986b20e223e8c35d070918462f086108ddf1bbc3e84a0789fa13cc5054a05869e0d2446ac6050c06160a023c04706491ebe65687ae8ceb235433a8a0507ae0f4c50a4a0594260f7450d467587be19d41ec8a0e90df21bc02b495592aa281c50284fb1419281e27c84fd140d25564ac895b09ee255271dc3bd164d38e6379806c9c6f0dbc2d783989c6b0ec47154e338a360d6c3764e31823e0eec2274e2f823e1182716c0f507e60342715c1071c2a38a6666841a9c4f00fc1914e2587da0d643b74db580c236d2711c0330639388623f83829c3f1e2c20e47d38fa601c265dc3f3197538761d88ca09c3709641c34e198a42070270bc77b0dea3856013810700d515e62bc81a709c5384e20680de8c5700943ea81a1049d18a6314862b06a9384616e867299730cd401f8cb899cb144c6728312995300a42598ca89c1f18941064e0d8c3e19ca30bc2c30c2d382e2f986169c130d741c28de300f9381e29385589c0b189c3434e038b660e62404c3ed101138062008dff86ee0d526fec02903aa01b26fcc96b0b3237e26fdc6eb0ed537e66ec87b89bef18ec219462d8c5a03726fac4011ba937ce20384349be30d3c21a4def892a33026f6c08f0cd935366a6877a9bd70d0c3af4de9820201aa6f3c40701c133061bb8cc09a13016c0e381651a11364e65083ed1b2537962958529076e0ed42ee4de38e0e1e0a00bc09307e6005a6e9c4b31ba53786091807a9bbf121c1c14ddd8ef20e020bac1c702e9376e32c84329bb31d9c3be4dd7906e107a6eac37908c1374e29e87a70f7137460a9853c995314f4654806c9b9f09640364dcd87e61dba6e5c4ab094e0094193832506e21ab26e4c495086d371e1b88cee9b8b0dc41924dc384c2032216cc70705b137060f681be9b7f0ef42254d2986c234a26dec40b081236626ddc5210dd936e6019836300f536de3838d569b6b14843b74db3867635126d8c44b07760c8a6d7c01b01c136b61b98812837b14840de4dab8c7a122420f461184aa18426d4c1f111c1369e12482029b4b10dc21a85f10c521772319c0931ad50bb631982ed0d09368e3cb86469b431e1c3b44d9f997a0bea6cec3070a61366e208840f1b3312dc26285dc9b2f0eec6cac67b08d1364e3c883469b23335c6ab8d8f8e0e1e526c6cb991956238268cc7171a31362e0d184af02d536261de89909b0f02fc1e64d859a9a1d926c1c5ef099936061b286ec9aff03a41fc812708961e643cd87170ece0344006831a9afb0ea42ee4d7b8e261e526bcc051031d35de09d813d049d35d61d288069ae70eac66bc47319ad35c6200843287870f0c1d44d6f839e14f26b6c181004935ae09383f901a1010e29181bc80830104021824e9ad310442078cb5960a0c524b5c36112d5218609b88608e8f34ec1aa471587e6048c068871502bd1cc61f98123196a03420d7c7470e6206ba6b3c811192d359623484611ac719ec251481d876220726b0ccab00fd357e09684791abb355c6adc15f0e4e1c126abc3671aad01e6091807900f5356604980a29aaf04b403d4d5586861b926a9c077011935460198363024603a4659c07b196601aa6a7c527192f019c64b462d88720384175862c9a9b1bd43724cb986e632e2238c4710831352e0ee80749a93149c4404d478e1e1be2103c5ed040d1eee09787ba9a8b12f41884d43877a34f26a0c3bd1a7f134c4fc4d3d86c2134c18c4d3b8a5614a42ee4d398bee08ba69ac31d03da133c2c34d33838e2e62698c3bd06352e662918165173134b642185dd0a560d52694c5230edd349e277831c9a370d9c68d420784c6081a691c0230319348618e82bd11c1347e20785dc8cbf197c42183549a3b03bc6524d1b825e01ea68cc7990895345e32c85548f7f1bec379873919621efa688c32f1a1713241884d098dd21bcc0384d0589920c52345c2ed0c661a2a681c4a709c533fe65b81bc99c70e741e445a58a4e16942ab4cdf8bf2185a66bc3ed083532861f68ca099a70d0c0354cd188961e763ce8768999f13142ad85f10629332e2f886669987156c2188314998319ec22f4cbb812603c406840bd817202f40124cb58cae1c1403d4ca581260342040c081195606f2651c16503793286236841a992f0ddc6624c8f861e321e2fa84cc97f700fc0124bef8b1e14f25f1c70100f9005e2908165002e0b625dac7850f1d2e6e38987ac87cb182406183e4973307c40de4b9786ea01140f6808496630d1420e4b058976132c2ee45058bd2141425384cc95c332bc1f98ae101a12bd6083806e95e308c43ec4ae1802a1bb24b5c4d30639233e18e856d10731ec43b547f7877a1f123edc37306451f3e1ba804501091f3631982ed04f51f2609787af0f8f003403d47c580660c6a3dfc07d001e06f23dec3491995114e02f84528d8b016c36247bb804e20e23dcc35707091ebe02f8d3c8f47180c669467587c2233a0ddc0610375070603081c0837f01840df46118bf618422fec5fd0ce919ce2fe8672819f017c06740d580be0352069c05f01a50c661848318863b) (q (ReplayFast.packedGroup 6 0x33604e802102a23a6204ec0cd02ae216c04e888902b6055c42d809d111203340318159029607920acc0cd02ae216c04e888902b2052e2a8814a82b30274444815710b603340ac814b8296221a0acc0cd02ae216c04e88890316060c15881e904b605b44248e9b0e821d6c0df884d05a6056417e86b310f20e5c0da85be8317018c0a588870aa233ec0f2409d819a081c424826d04f2062c162809c84f30334103884900c6008413c8e9d031e07941568613116617ac3f7809f10e10ab603180650b66023213cc0cd040e0d4c03180210aaa07940c781b51cd909b6103835300c600840f381e1031e39b41368515066215520abc2790576055a13cc0cd060507a6066828103d20c0c42d41e9819a09e4424820703d2222213cc2830e7907a6031828103ce052c443855102b7222c353805882971ac402c40cd82960334426815b00c60abc0f3415b819a21340a5806700c620cc0ad827904fa216c445829d163e06ae67b8c3882b70334426814b0042056c1568392819b033442d81ab03d20adc0ab41e98296033442d81ab03d220cc031802102a2261a0f4c0630bd906ae066885b02960d4403180650356079c15d82b9011a20146868499086d06ae0a5802102b7064474c409d8fde027440240cd819a20cc0a58cf5019a00840a8c18d00aa219a066c2d302961a3403180cd110e079c0f2828102a21d740ac82fd04a6095c35f415980420ad443c815902b620143f782bf1af10546031814b03ca05b40f382810e860544444825b1d3621240c18e9682a3018c0a581e502da079c14086cb111606ac417818302a106ae0a581ab1d2d03360a5806303ce052c066861f05821d743a1806303d2079230fc28105120a0c44588490d7a1ae470588791d3e2222160c68d00c6079c1c982bf0f3e21220f4c16d03d20b0435c88491112094c74d41e982da222c1c982bf02a3212412985e5044503362c782d305ea052c3468063069a0194446861f0fae1d3c3cb8151100a0a1c70780cd011a07944108917092e1b8c1cc805519f5054617a827102961a3403181e910f205440f382bf0c450546162842f02a107a617a814b00c611ac37182c503d2054415884311c1621c41ee87ee8c3f189416980650c3e19cc41f855f04091afe41781831091052e03383531d42155432d827d109a19640a5885b02a3019c0318119100a0a1c42f414b80ce0d4c75085550cb6196403180650da61afc43c888d0232186c42e808d100a20840a5885308821fbc0a88be49d43018c03285b501193a7e1f087ee855f0abc1c94e9d8a2a336a74dc5e104451cf614c884d037e222a311c84d05022124033806311160b2c2f286230e792f360e38bcc961f07245874bc1839e2f0230fc5670d3e189470845fd8c3e17f2174c2e904fd3a660318cf503ca20ca74bc06303ca079c010818f057e0e4e1c988049cdb00841038cdb031d0ac6031802103ce06420dfc067056209f200bc02b002d06ee2f48cd481ab1ccc65781bf03760d1400980d49ac30da46b08b988e5b1cb40bc482b87e639b4415806e90bb019c032814106a20d3442e86d30d7e117a2f6c2b303cd098e2f682628fcb245c3f2426384c6186239ec117082a192232bc3630cad07e6118873d03f13a560e780709d2700cc15e896a9d2309141e44d339a66112a747c7070f413a363e287789b7f0fb46df4e8b820201ba744c11303b13a1e08780748cc319842ee4e8588020db424984649d0704140384e819022380273fc487070d07660ec807490071df4401422784c2089a73ec0c702bd39ee0b580248ae301143c085710f620d142b54753806625aa152c0930e161c5c3a980a1019e053c15240c381860ec41f14e79906e107273bcd4d071539d63c2877c805f00bc094807a803b007467383248f6715b439d87b29ce70dac199803f064939c625384e09a671e84383807a996f071c6998cb715e939be16a81fa9cdb03d40684e6b999a01ba734c4c709721772733ce1b1c2915c61ba87810ef21ec43ba844d0892047c1dd8085065207b426785709ccb11bc1c44e6386f6011426e83249a6b0d6c2ca83868f8b0d8c3e2474b86b60e122d2c4bf03ba169232bc03319621d8c69a807c868f017c29081cd04e60d1c3a586570e7203540098e189b6f1fdc0198db70ed939861f980ed01a1397e081847307da1eda72ec3870f4e14f272dc33b062138be195830c9b630fb43ba8cb108e6355c096802d1b611f163b18cb100661f1403d83bb1c5d396625b84c5108610ca72bc16503793956195830e99a7334c3ca4e5381320ea2728c4970b6a0e62727c5f10771393632d855c9bb7100424a8dda9c5338a40374df3804e01ac12c87b89337043c6f9498d93360f7c4c64e4b8efe0e0a155c2ab00d5392602283750645391e191838d06e21282722c31d1bb20e12721c3571c8312341c140238046063a71fc47d070537161b187c4940f0d741c14975820a074403848f785e61a2247ac11300e90a864038dc507910a6e2d08c3c85230a6c1508291136123ce47a895b11e60a0c47b495b91ea0a1c146897492af281c4ad84f112ad25fe1ac897388ea0e0a47ac8f512e60a5c4bf4e3b839633dc60f4987930e33dc58f81cd1629261e1eb8b2a930738ec590497d9c7e261c4be8283130538fe71f897f051e25d271fc289053225ca67bc1cf19ed) (ReplayFast.packedGroup 6 0x3e401482211dda02ac00983ab05761cb21fac4910b360e2a1f3c63d1d8d0a9e15387550a85005e0308016821304241d9c645083d0e06254853086330d5c2cf83810efa1e143bc876306121dec6da81530a42018471283f707ea0ef418c83e307ce13441d984ed0c1a14f429d81cd0b152bc617b8af09cbb009c7694d1d83923972225c44b0b0134661fc8d191a39390e37286f50ef6390a72ec5210966167c72e4efb8dca3be637a877b0bd92bd60838af5143f287c37c4ef786c219c423b83bd089d3bbe1f68eee8897112c38d87a09deb166466fccdf1a853bce25883148f67148c3d980429de313e40b94eef877a19cc3ce8d3c99bf1d9c66f4eed805603ec11080a09dd702dc1e64179844205e26a6c35b0f4f3534720472d820a088439680708c571e9c75d40d1877a049c22583f901d61e643cd87170ece18ac0684a21839a033a50fc7911c3925764ae8a1f09fa2882774c2690ce910a6214855a9dcf198c7574ee58a3616443624be581f221d2504c65d1d5d1986329866090cb2f9461843d790ca0f5a2a4c5490865256613380c892af255c5068a0909ea2562730c48b1191120624088c88f8f048c3e38e6098f331e42cd8c3c9dc719646e44625807e0ccc3124ee18442241a76fc357070518ae0068158834b18ac0d2824e9d7f0db42498ebe97cb30f4248847b17c9299e138882094cb299453385dc9dbb0d3c21c4b8f86b62e3a5e6c3df11fd2f1e5e68bc69db7198c2ad4ed9825a36e276bc26f019139b62678e6c85cf0b9c2c448058dea201276ac24d04760322769c0f900e13b4632e8114819f09cc70c8013019d3b3e6a682c4854f18fc17c82a68feb16843fa4e518c7e3942766c78105893b2e31e8e509c27047c7094ec9807e0c9a763c51b0b2614ea762c10518613b0e301818a9d83084c10a82c69d7f10043e24e518b26394275ec51b0b2a14fa75dc51b0b2a14f275cc1f10f7f1efc0364eb7930e038a75ac7670fed3ace24c8e369d6301141914eaf880e044421b4815893220526b8c4931ae1222e2ca888a9d5b11e470545eb88e617aa686c40d1a193aae083863d0fa53aa60b480249d4f101c0714ea5839e306a74fc35b1d3d3a8e0e78c2099e30754678450d8a1a16ea64fc359193d3a860e78c149d3f146c2b647cb8776047c3e54ddd8b2a0d6c6ee4a0b94163a766ec81589d372bcc1fc8e989b7701846dd4e999b6a2c5266fc77d1415185e1a48cdf0c2e10ca74bc7a70a8535ae38b8d6a9a8b031c6a247ab85ce1a223b9c10f080e01d43d5843887ff0ffc3b94e6d83da062a069c0eb04e6034a3d5c1c30f5532a60308ca89b9310046e44e518a3614fa725c495086538fe0438b229b4f09146d34e3b8e6a06f204ac0950049388e1ab83591885386e290851b1841383e1248237019106ce0d981b1049d382e1de844a90db19bc4364e038a4207246514deb839230726e7c59f0b2a31b26e5c59f0b4231ba6dbc47d0f852e5e08f8b969a130dd46844db18c7e14fa6bfc6ad004932960738ca48f5b0fcc6bf47558eaa1eb26c0c013015135fe076841a816702cc04a866c9af307fc09e88949ac3017c1f98e7f1c661de26aece7f10be1de26acc10f080e10e26a2c0fb02c5112e09383f9089534ce07583469a63043c695c40701bd34a66d283549a3f044406f4d1580ca344e01c87d4837303bc0dc4d0d8272225400d80e29a131814303804506510e166e7838497d30d6c1ab8be899f71814194404382ca010a66bc10119ad33d61ad8599070132a61f685231b01034e1fc812701a52b861098215059d286e10c821501c1261e2088d1e871311f41c4495b8ef63992464c60d07d122ce2f9822a911b386c035488b80da0d6c37e488986f20212443c225032508a62fb822890f3181c05f824e90e70d9443945cd8b9a372a438c0291a1101e607380788e6303b4398471581da1c52433c35f1afd217e02f8ae090bb07c46b0482b81ea20aa42dc3631b6d0a46148895a8f770fe43dd485383aa32a212ac0611a51056e12a815a8fef0d8c3fb484d850238ea424c3631c4520fe1b68e5085e30de409e82f10109098613088c88c2f17cc30b4833816e061a356c6070d5920be1a585589043148c0e0481b880e2202409c1f1025a3582402c77b0fdf123450347d78cc61bc23e5c3ed0895159e2b3844c8f3f34542c14509894e142444947978e1e1be4372475b89860c4a3a7c59f07091d06243841a8e7b0cbc188472386720c42378c407022210e2369c3bd128d1afe00687230d731c2c051467388f20ef41af844a84b339fc12c8e8a8c930d747104633891a39f2312c36b0645188e2f68a1b0b01187e1b883548847108c1aa45ed86b238fa2f5c3ed0839162e37887cb0c9116161b7881a8b03039c319451583ba156a1c9c0e71ab10cc62f5861285fb1e340a9841b068a14f2169c3b50842204a162c35b0b2a0e12160c3370fe10afe18483ed06be1bb215dc4b106190ae619b8e02856f0cdc6a242b588360d643c88e4a856311fc70a8107076237aa157c3671b610ab6197830e84f304b41b3847307da34ca136c35d1bbd081e1ce83c683d3167c3dc41bf825a35720c5c58b069616120adce9b1a2618420acc35f1a61055e05b80c882a315fc2c083548297214c42f40cd80ce018c695409d813a0d4c066855700c60194046839510cd)))) (q (q (ReplayFast.packedGroup 6 0x1de42f64f3b8bda378c6ab4f39896e34b2731c065065e398c1568843076a36b278dcd571bc60e22426c32f007e015a0d5c84d03551a4633786909e331a6c78c481b80ce206a12ac30904a935d605f8f1a817702ec6ba4a85805a2a122b8c3650ae10a9607d82a49b4b0d3c6d24f378c5e0d5279ac4831c513cce06383e8907b11fc41e4f318bea0ee24b9c3590ef225ca690c0330cf60ddc2c4858303da133c69047f786ba1fda3cec4750f393cbe1b3805d19621bb40088d5681eb03d41b4812310be1bcc6f48001000a1cc2796c3ab0ebd3cae09c84ae9e1700047854f2986761fc2783c77b1e0e1de2793c12311d13c962eb84cc9e4707742ab4f218f3e08022e3c5d70b8e0ee278fc3370b093ae60e78eb89e3b15346c140478642011c6714f1b88aa338a57ac1cf15e928363068a0c90731d4c41c8a3f8b22134c28d83610ad927c651e8a390d2f28f451f46918d2228e451e8f1a8d231a5c34f869113e128fe3558a3e947b1ac434d8a3c9e371a5c34789ec947b1a9c51e4f198d1e1a644f34e7d8482176c1e44cbb88f239f2656c12f197632b46dc4a1f9c2a041c50f4f1787da38d266bccd7020236443ca8001068637a274ec73d065e00fc2e68e3a8f3b3a741c1467382b21e7433947f788ea0e0c6ec87f68aa70c5403a855308713c56188830f0bea12a42664f1386ee16342c3867b0b7d3c46295834b007e0ab45fd839d06453c3e0008f0d81fa3c2e006881c8c3f1034033861e9e13077c47a4f078e2e32c43e34efb9bca0d52760c13908c93a9e031830f105320a47004a1583be196c50a4e37892e38da71dc73d190e0ab2444c10d03b112be01c88888347068c25784e499a3048c6dc4cc180de1bec37c84670f222cc6598854092230d9c1de8cd11b89143e287889891e71324391429191e60a444888903050a2412488c2950516244234eccc10d3a279434f8a2c9a2707440e38c128d3b1a7435a89f299831ac4357869713d131e671d870097f7366439e47fd987a168c63c4457880233043fe877088a3115c228835495c303d403543a5874a02ec04d48538b3e00a40ea885306820e12556c04506ea0c92407c377101d286e2938e00937712f41968310936f2a3c0e38a9292ef0dfc04649458072225248fc33f1cfd1d5e25e8554875b0eb43ab4907906e377a462c1dd0321230603188b88433073c0de4215842a086475348b582ca05e60158178850f0a1c3bc826c8a6b1e341ae805d090e03b41f98e7f0ede14d420e48058ef21fba155c0e70c650a1e6588caf0f8d085e40286e48323085c10984c9032106fe11081c512ed036e0e787ba809f009c155402d94fa013c55888b5010e29f40a288b91542013c558802d050e11ac11e8241042a086452f8147025a00cc6dc87010f1a1c5c06d8581037e29d404f80e31a620fac20d8aac81b7085410c80e501ce036c53a48b9842e08645fd48b59df62922146c10f1225013e1468aad14fa05142e582330bb609041dc80c90762031c02788c4851b0a1c53e823d046612541828acb018e00b41438a7d04660904064828c902f247c1478910851b11ac10a8213051a2a6c40b82cb0226292473b85a30b422adc6d98abc902f0514217891314ea039c027889e851b085410982f9102e22e4460828d085e22723f6c1f1152505560888912805b26ec4a2823d04660c1453e82130fda26dc5658145042e084c10c8087004a297c02588b5028a085c10c802506ba00b417c8a9b02aa053c03d8cb10ef2084c136890702262ab24ddc9bb14f9251653e8945061e26ee0a2804e928b26ec558828714fa051411e824104260eac50d8aad139229d40a18127009e251250dca7d15c203940768a1b14e92b865588a7d028a085c10c8ae114be3644016802495c305146894a1b847a090410a821901b634540a349c9885a244a4ddc28714fa05142e585db092a013c4d9c3b9061d013e02787d492170dfc24e4297839e2a4a143ca7d050e0a5c48587ec930b077c03a490b810e297c1ae8aad028a03f43ea802d009e0c3c1d58d911562242c53a898181261cc2485c40d021a286a3f6ca7d028a0dfc3f6429794fa05141bf82970fdb344c046429794fa1234143823d0466044c14b8913157a242c20084370c7619741828acb1d8216840e18a930a421fb2485ca7514fa039c4854913880e286a485cab114fa08f41208a750286049c47442978226198c0ef8ae0850f29f42468a9b047a08cc17f837f042a084c14389bb13920a3414589191e0e2612143c21504260a1c4d98297052a244c7838980850f084c1418287050a25ec4858f0780e634540464eb180e6047273dc04506ea019475883250d5a136c73d4d7f808a0dd40328eb1003a35fa6aec0ed1ab93c1614e81628017002c0088e329e071c840af43b382060eca728c1d71ca13a7e19687f0972f165469a87810f061ca43d8815f172e3a7a256c4ad09c53b4676884329e03054c420415d823e0a0c0ae4ccd999a107a35bc64105f21ada273c4e71ce2339c0c6488b83aa222a77fc1cf00d9256e712895a9dfb04e40424d558c7a122420f8d550f29375620681391ba937de4478315096212ec29d88431bed3b4e2438e668bc718ec20f43ff8bc60ffa763c1cf1115392e32c855c8eab100472542a781f608840e9863f054d162e25e830c87ef075472e86f70e1a) (q (ReplayFast.packedGroup 6 0x18c54f8a9b029a30bc1b9829b061e0c441db83b51b5a3ce42028427160a0cb60f18074853705341978c2e829b01e461a89d1186226d458f808717a23cf45b6407993a230c44da8b1f00c62a7c54d832d185e0d2c24a8c3d06062f4403c8c3b14363a9c61c829b0fea021c19d8053018e1de45b685bf117e32c46dc8cd1029a2e8c08788a280f30d2c5e88495187a2744618832d185e0fd43be878500f2031c18883150756398419d8c3686970cb4617834b17a212f403c8c3a897b26d458f89d118620cb4617840100c62a7c54d837714363a9c61c833b010e30dc38d8b6c80f312c44da8b1f13a230c40438b6d0066123403c8c39097a1f4c61b4079858a1dec3bc81530e2e32c475d807903863a1c5d1434b865a30bc20089b5163e018c54f8a9b062a0edc1da8e8118760d2c1aa837917a22db418889d1186212340638e5b00aa014c61b88a511be13e43e3434b953e2a6c4da8b1f062a0ed403183b71d0230ec1968c2f08022744618834b0a9230e416287790f8a021c5b6432d8e7a26d458f89d118621ff419683b508022a7c0318a9b076e36b461d837106aa152461c84a917a236942ee848d021e18bc69a8ba308ca1e0c08f872905550cb654d8a9f0802018c1b883550a9230e428c830f062a10cc5e8832d095217bc2468c37099a167c3f48df68a9337942a483148ffb26d458f837100c610041aa89d118622a7c54d8495187a2f4406389e11376379450d8c37061e0c543fe85bd0c1a014c44c88e493c330f44da8b1f13a230c461c829b13c210b41878315065a014c61b85bf1132183447249e1987230f42358063153e2a6c03a81c313c20eac1db82d3187634d43bd877d02a61e1475d84b106220cb47308c3693c3018c18a84390c5219924e8c9b501162c7a4dac069136a02243918339061e2f445b683ab076e0ed40a2802701f2031c4e88c350d7f04b46af86bf197527462588a9f15360db41fb87470b1e30e443a8c12936b2c7c6188bd1011a03e406389b51c8630ba4dac48d028a2a7c54d832f0e7a0ab41ba8aad076e0ed42678e631e7230ec5cb8c38934f183451b462b806625ac2cc862a8f3704b477b8eb50f3514d679f8c38802b0d74091873100f600543808cb10ef214d20cdc19b004912ae2558024932318bc34149678b520e624b2c35b0b3239fa0fbccdd03ed1f06032837b199118462438dd71bbd17862f086111b461f02067c7170e6a033a068c35f01a119ce0f8883887f311e41fc812706be382c3398799001a35aa4b1c5c519d92586255816a88ab11546c348e38f1a054c59843cf93c227441e789d691a713cc4b244fd89fa234c4b184ed12cd234e27d84f5146113f627e84f109ee2582468c36b06a90c7e3568025063e03041e647479b7a1d1a465c1f1134d0a1e1ae8286903736e46f18ede8a8f151c1aa47d18a4e37fa392ce331bb91c6e74681e88c5737643e8431b825e34620dfce9319a101663158d34809f2f840df8c570636013c63a80871a9a2cba027c31b037e315c5f08acb00b22b3c38d8c610e4a021c188830f165e17d41da80f9091a398c7408e23009d1c965f081bf18ae0c6c043832f165e390c625471b863606fc62b808705622cba18dc1bf18ae2df41ae8be11596016456780c7091a1c6c630872506760cbc0298c6f1896216c0198c6906360c541da83b71d0231d43e9c5990f8f1d4c3aecdd907150c6e6258c6f18ae016418588990eba286c63985bf0e9e372c3bc88d311ca1d8c1e8831a8ebb312c6378c5718ea16f4738859909a6238a392c71b18c22f8406381bf011a2df462b8311061e17d43928c6f11321d7463a85bd0b32232c70780511a06255a3aec30f076a2b2c5678ea7102231a4311885b1766206c6254725861e0ed41d585f5096212340638acb00b22b3c3f884b5097a30344218c7300561c9463a8dad1d4e312c42d8c688e4b34d43bd81530e163aec1c981c31d0e2eca38dc1bf18ae2f8424680c7011a2df420a80fd0762128c392835d04da1d7c491877b0e521c1c38d80730f1a058c3e38989083e2ecc14e89908e4b0d7419d832f00a601541368c6f18962344452877900660c2c3b18d2711bd06fe5f081bf0672022c044830f165e2df46308e150df21e4439386f70e1a1bcc6588027075603f45668ac9103a031c241800d012202ac71a841f02be058c19f812b0532094c03e82fb0eba308c0f78230837f2f840df808b165e009c07c833901121f4c1fb8b7d0e1a31a439289b1825a32ea3e9c33901120c3c5be80c70756028c0068d5f18d20fde249830d86da0e620dfcbe10e460e5c1ca838f061e2b2c02c8acf076a0edc0df8c7510220d547008407084e31a45d9847901ce248a0dfcacb159e01641da83b71e7231cc063858f0abe146c2dc87f1096a21dc60688430c520c3421b8b2f022601cc61e822f037e308a186c02701f207541fb8e5d0fa630f436286f70c7612c43868eaf061a2ecc1d58392932b07543624991821a30f24a1c0c70725005e0198016927f07fc44a44478822103c43b444187420e7c070429385460a4c4d8443f86920d2c31c443d99f233ca14ac29513222504223899c852b0a5449f843d12850a5621f844113290a16142829d052a26d251cc691147228f44f74f3f8b2a30ea409cc3b17fa2f445b6881318250f5e04583d7163d3cf60198f3a8bdb) (ReplayFast.packedGroup 6 0xbfa159c25d05660bfa4bac401086d1bf637e806e8083010404248a399a2228c1c941a78b06069c2c445638992155a2b0c02912e90b560d1802484af0fb41ae805d090e0adc71285630ac201fc747844c835f0d747838386832b0b540ca8257035d27e62d88e4a899b16b42d484cc93eb022c21e48b98a4e0dec46a88430f811a9e5128a270d4e278a1a4c2ad076a0edc39e803f065e0d241a88405064222e42e685dc93e32264198831493d30cec72d830f096a13041da88430cc210da4f0ce7113f127460e78b9e937703e40778b94936f0ed44218d288643181c3028320936b28b451786a713d1207e421881e8ea308e411a81468e3f36f43e840a983a608840158ebb173602a2238c521039214f216dc3450a7508361f6863d08e104c616d820d02621c7c3a849b385ca051a4d7c35d00f6378c13649a9881a037215ac46f07da0ad24d2c1f1039236324d1c0631d390aee1d582ba934300fc19a805692db11ac02c493d9b72378c0f447fd86da0d523e9c7fd0fa62c0249cc36d08120d52499c933127a1a8449849338d361acc49944df8656342a024c04909be0c9249bc37b11d9195e32b8e38926b17c4488c39f077123c605a80c890af14840e6885691db10b4213843110450b4e1db82d291d71c8c2538e3a906b183441a48d1866e0c4239fc1c71791082e10582d70e7e1fb2134c2690c291fb62f282990445066e0cd80568183030450942a1873a0a823ddcd4b099234146f284310a291ece1d58ef28e2b0dac19983988bb3024c38a45cb83e200a40e387be8b6b0754714429789a61eca11fc8eb052e2a3c4798abd067234541608ab7032217642e5823f047a08cc10085b506de0e6453e814511721f54272804d0316255c36086148b6b08fc11e8201156e064456285d10fda164473988d1135d13b634889f113e90a5e119816d047e0a5c0db802d154e13b455b81910b9608cc19c861912ad13b62ec823f09ca00fc53e81450fa90a5e6d988eb052e022c5244297957a022419b8a5f152605940e4872309620a5c2e585db13650a5e014819107ee2ac43dd872d14ea055403c42098c7a013a0c8c29709da08240e18191136d0a5e2768209052e2af2276c8f11491082668a88ed0fda23b4562820914be23ac2c784ed156e16d45508e730a061c8a2dac033157a0da439184b117c6146c6e844ed958a2af427485d11ce620e4550420991da08fc11e820911d6172c11985b30b6a174455b86150fda0e5427648d1958a134c55047ed958a1fb452f44ed934625b44d2854f09da2682349c53111a11a3e3478693135123b647688f1811623aa477ccab1c7923b6475858f0b52292455e802700da1bec23388ed0a7a12c4391401786120d8c00b48ed8a422a4a475c02d154d1d1e26287468f332f643cc8bd691bf14441828243036d234e5928c03038e3062409c1b910262be40738b08914b2cbc31e8b2a8b9f173c1dc48a399621c22418c0ed1e4d204e0788af290131b6c2df47c7804e1f1a3fecbc703aa2f023f4c35300491f4e5878afe8363101c201809a82cf06c40b347c7820e38546a380aa8f87200401244fd89ea13f449b44f589ea23b427688ee89eb13d427d89348acf159c494479988e611bc5ea4761880e10ca390c4750f85059e0b3818c8e370da4362c51b1d7117be3b08c308bd73b24191837319cd159e47584f5124913f649c84ef11e113ae27e84eb146a234c519419d9ada08a20cdc19d033515263dc8dd91b8914d609187c91e0513e63908cba87af04b423983ed12210d2e297835485f700a416842b7825a0fb41ae84870e021dec3cc807f0ace39fa03cc07918660adc618847f06962db41ae83d70f061ca43be87850ef21d8c658877b0f1a2a7454c8bd1005e0ec407e8e1d018e18cc20f8c3502c604ac17d830f062217d41dc839d09f230bc1b88e2689f3238442483e903321a9c12d8d9e85f72a7454c832f06760fa46178c370c1a183c42482fb09aa32f215bc3d70ef61bd403c8c3301162c7c5e88e8b056e23cc0d543d797a20d2c03c8c3307ae2c7c0468101056e1c8c47982c1096230e461b84f91876146c2c881ab0d8913e603c8c3306962db419c830f0756335c61a82b711e630e40808e371aaa30f225ec0fd1b210f5e1a58b6d00f230cc045826d18610ade5fe814506962db403c8c33153e2a6c0348101005202346f4872306721bec37c84b1061e119c3c883ab19ae30d41b683d7056e20fc6de8c37023a30f419887d106aa183461d85450b2e24ea1ebc36d00f230cc61c83d71b5630f471b849718760e6428d8bee869701e4619808917a230c4243834b185e0d5c1c180791866021c70b8b1e8697021c58f8bd100f230cc1a5877b0dea37a4745802917fa34440d5434b865e021c25e8c351c920f0403c8c33011230c45e88487163e0d2c19f8e34897b0224618897f00f230cc1f6808918620d640438b1f00b62f44080877b0ef21bd43c68de91d1617ac00480290dda2ff429b8d1118710d2e197808918622f44043807918662a7c54d8e7f0b1e0d2c61b89650b3e168c61d8c39187a149c6858bfb0c9607842ac434b997236cc29a432d892e20c214dc63d10110536072832c80f301e40a68c2e80f327446188079186a26d458f8475053630ec043873d17a212c43118ba31d0e070c02c8c391a22204a14dc9b5163e))) (q (ReplayFast.packedGroup 6 0x2a040d4837b00ca1ccc016825100da2f0c44780ef17ba167c0f4877b02a6095418a83b5102237cc1aa8407137509564478a81096212ec4218355179214646b740ef8e6606a40fb825100da2f0c540837b00ca00b43e08a1b1a0a100c2038bd9078e10844768b9508ea0ef4077892a80db2f6c032885300da2f7437a8a1b0ef625fc5ec425191de1cca036c0290e7e01b20fbc1a90e660d5c6d9833b17ba07dc1c1877b0dea37f43f88bc283ef0dfc519848b08ea013c5ec8457061d06a6057837f011a02bc3998255007201dc1ab802d06fe2a0453d8a7f17be165428d82c511161e045e187b11e522f6c2698df91dea28fc2b58001006e00d45ec81ed05ba3b1c1c283790ffe07dc0e1813d02760944273824f036606a212ac733015e01941ab802d06fe20b442b8a8117ba2f7c5ed8d051dea134c6fc85990f722f245ec80010ef61e0429183790dea09543d8856d00d60fac0f683550ffe379409c845890af36cc5ee482d86ae2f745ef8bc31b6600a45ed85990e7e0e123d7c67b09390f760f8852307b91cce0578b028aaf07842ab462d8b3e329a2f1cef1116911163998763194639b4424429786ba16640f8829683bf1ebc68d414d821e0264316412f876e130418a40af810e00b40578bd315022d740978e891e1223d45e18bdd1792070c4d2852117be1fdc5ec8ea706762f6c2cf8dd2825f2f4c0438b5d015e01e45e4814d17ba1fdc5ec8357150200b40e6852101ee2f7c753833b17b6167c0f4877b025e054c6d8804e829b2a0434f8bc3179200cc03181c504222f7c50d85e2825f0c243bd87791b6a32c43b18db91b8a047c222877117b103de6d48de3058902be04380f717a62d745eb830906ae04bc0a68bdd015e0fcc5e48db50ef6216450340af829a2f745eb8281172a0434444807517922f0c0e1816510b2148402e835706120e0c3bd87790e6a36d47128cb10ec607041f88db91b8a02bc098414d97ae2a04031802d03be2614293810d172a32b45ec837706aa10242058ccf0e3e17742e38314825f021c5ae8bd317be04bc54e8bdc825f00cc6fc8db317b503c63bd878d01e103de04380f717a62d744168bdd10ae167c5ed8f29029a04ba42bcbdd17ae01e43dc877b02a6215c5e44a9d97a6021c5ae803317be165470481f1179120b60438b5d17a600cc6d98bdb1bf22f7c6a785e38fee2f62242c1dd0992178a1a3ccb10ef21922097cbd700f219147948e5b10b22f0c2588a07156e238c3bd40f796122e540438bd316ba2f5c03c830906ae0fcc07b812f17b21214027864117ba0d1c5e446418a4e20b2242c641090a39e4503482d8b4e2a72097c12f10592c3e2588e5a96132e540438bc917d2017c5e98bdf16ba2f5c18485231b520fcc16c49b78e723b322d8cde50b62345a49bc88f06f60194188830f097624dc16989b696031e3c386800495ff18147614acf838a0842566c1c511692b2e6b18468959319ec3664a8d9aee0102507c4011bdd247e58188ef85622f5a42cc37f1465178e18a83ab00ea156c07285e28f6f042c3db421183e223bc5cc420f841e0844374422d8bf208b2425c1f1141d20de3868d808feb323c188441180ce10446d647a98bea212a229c6251ce61c8c502850919de213220cc3f308a50d0655684d71cf5096e0458c4f090e021c5ba8075140e0a1c3bd8bab0f1a043403c83b107650666733833f1c5502ae31e85a101560eac0cc853f06820d141c38837083106663d484670f221e0448f84188157168418a84b11d2e1fd2052c0a5010e2d92052c483151a00cc3f789af0ef61de43be878302521e343858cb10ec61e1439480c701fa0ec420f88e110920fa40b1819904b6082c002c0ab000a0292398c03306c61cc40028d508c3f0cbc788861e8d4b0bb450d86a48fff1ffc046468790b23cdc343495786ae39124aac95511b6255a43ec30907da21f2277c4ef109128be3918a2f140909d622c80e904e9116622c8b9483f30d8c0178db911c204ac0fc4ac5865e392255ec3950b75191e14c8646956f074c03c4ab181fe075c0374257825a095a416c46f103509e601982788ddf08e441646478bca1fb43778646954f04344c24aa1891a2fca54fc23b048e0bfa462cc51187e134c62a47bb8b2a2cb2232c807017e1192396c02b0e591a7e46287ba8bd700fc2f54293853a0a4a34bc69f0d2d259e1af8eac865b0db419645e786de259a134c5e704d1281619c830e80930dcc024431988ea0c623deca050f792a761b18d20953716546b0472d83a21cb254cc0271d551a5e2c78696903b03f440e4457892a115a445c0291115097e0978b94845b097c11642f985f201e2173c2e305cd0c0611b83008fdb094c3f64a218e2e1cd45104a938bf208ba3efc605048e092c30187de835f121c0d74a8f9e0e39fa53ec37900ca0d2e205834a82fb05f40124a759b420f8a52fc409122b0c44798830e902f16842cd8c708507205c1418299122903c61f980f11079034623c80d09493168c02746cd834e236c2c142698d9a09a251ec4091cd128de2058e6889cb090c272879e946b1c7c1884a038c1a123c50148cf8a963c521f0c35707c639d41c143dd86c2233a1edc3db07ba0f844c74a3397ae11fc5ea409581fa2c9201dc06700760252518c40d06f23b02283c5071ce128be2e38c86945b08dc6814a1384ca) (q (ReplayFast.packedGroup 6 0x16ae1f8864685b7191416d873e82b712341ab83830ef61e341d9877d0f0a03f40638dab0e26056c1f445058f1a352c072825507e6146420e863b0a29010e0598b290166010c4bb40d1891a0344573413f849a091c09f87e68087010c0598505005a01941bd833b1cb60c3c25a84c1149a207a282c0b3165214140598b2d00da12342998e5b096210f402c4505816608463dc8b2a8167010c036802d04221f14059843f10b6318c3f78779196236e408f8cd110b614cc097833b1cb60c3c25a83b5156a2eac2ee8e870b5634c221fc7c5010e2ddc036848d06760c3c1d58b7501a30ef406383e081671f14031806d005a0dfc05980d110b610fc64e8add025e0cec72d830f096a0eac1da802b018e210c2ee88a310222ef41aa810f082e141221fc06d10b636cc631441793d2198413b84a10cee10fa068cc071b66216c60840b3882e02cc39d87c500da3c240438b8b16fe0ef40688b57021e101c2a983b7040e178607d8221045e2422059c7c51b66021c097806d091a00b41bf8b8d14e20ef419d8e5b061e12d431180c7076a081c5ac85dd13ee231c087861d094210ac0598dc31dae248434689fd137e27ec07d85e08f8b01b447188ef1222018c700851906ee100401687ef0ef61de40a98cb10f8a36e424a811f0fce3a9c169833b062a37ac6e588409223301c016833b15223a9a477c063143600b45608ea7067631aa471c02d010e2ddc19d8a631d4d1cee0438b90870b149c68b4211808601b410883850e76238c4d287ef0ef61de40a98cb119a230745cf8e5b1d0e12c40e18eba91c7301c72d84b1091a1fbc02c8779038632c47438cd117391cee1c2806d0e7612340438b771cb612c43f9c0590fbb070c47a8ab68edf123402c473b870a146c2ca806d180e396c2588087091a031c69a80590ef61e0c0e181530e5201d447a853b01ca3c145b4438580da00b41c284450a6631b45638bb11cb60cec3f7810f1d0e0c3c3bc83b5196221dc6dc811f1a5616ae13b81e2888b11143f74385810e2dea108c04300da0e1402f8c71181200cc635833b061e00ac06383ab11462ebc74381c30422307a282cc39045e111e07d8ee080bf010c1c2844700663c2402f8db300f22b3c60e44479b6631b2222cde319a10e161c28804882f0e1460442f985f2013a1c2c087068f36cc5bb405f9b66301a021c38500be010c057c07712ed02960578468810319243bc8cb11b522c6a021c38500be2ca41c2805f15c60cec03680a5090e02041c2805f06ae0c241bf8ddf0ef61de439a834700862cb45898b15087a07940b285211c0626240e081ed093a09c4686404396262c5421e8ca900862c9c0f68f2a868f0d5c6ef877b06122bcc1f98e9885b30c4c07e8d728157023c40e40a5870a017c5924081870a2cac02fc35700da11141a3805f014a02040558c1d02ca072429082d9082e043463189431c81105e1ab8c1d039201e412dc4870c8a040c6ef86110ef60eac77988e2815701b41438bac810301b4222834700be029439d825b00da396c19d830f090e0dfc4d2816503921bb40558079021a013c2238081093a03f449140818b5614842588033090e0d5c184840d11de19ec08f8db901021c0438281ed02a636d4393818b0a82105c0b085050c760bd436f44478a420b644bf8c6684b7396c19d830f075612c40198487005a096c0868a9500ea111c0e1805901fa30846c889111835096e72d833b0962121c55b807903c601643ee876f04b6308428c8c968e770a1c5cf8287090e26940e48521176202ac16c804f175616ac3f940a5850e301c19d8e5b173a0294258830f0066121c016852105b21bb403c810d1522301403a8447038601644888c0a8ddb14840e687dc80bf0d1c2228a0700be11060438b7680bf01b4243833b1cb6021c18784c10756017c5b58165039214843ee8079021a0ee407e84410ebe09c439d8e1880bf0cec18783ab090e0d5c1848b5500be0fcc3d6878b0dda14845b54a07810e2d9a4f6c66900f125fe32489438ef61de439a8cb11c3236e41388e12920f241c72f4347888a20141a38c6a8cd303f4334434780da216c0368943068e36a460f4943850e2ebc19d830f1cb600cc6388c65081a2446477811f135d23be25a802d06fe325c1bb852f0fce1ea46b248b58ef61e0c3c6870b0e52107c002829902c520160438b788cd30884389444580da215c62d8c5d088a300a31fc68d0c7e0c0c33489ec888b20142ca8c1918be14840e485a10b1e013c42d844518b1201672d84b118320724290853d08ce1e043f744458cf61114402488b9e76316242cc01302f1215e0438b728fbb19141878311075612c43ee83b28fe719ec32484450ef11dbe76c8d8f1cbd0b6602e835706120fb416c8ed88e27121c1d880c70ebe1c4c002473f8c8a1fca292c5250edd1b0e3bc8cb11b522c621eec0e507560f721c2c73f0d861ee46d9806d010e2ddc42d8287070920b626289108fe31de41c5473f8d861cfc3dccdb316511cfe1ab806d1b66377c3bc8cb118da021c5bb87339b523072361cdb318b5139e015894288b30ddc46a8457998e0d521eec63b0c210e166318d4f1759095602f8dcc80db01b45e9425184ee10fa0fbc03307b906a61a78acb0d8504c6290862c815f19ec25187c4815b02b4098406d80da02bc4bb40ef8c52104a036c1f717b6) (ReplayFast.packedGroup 6 0x255c26a81e90f021bac3bd872b0e16054c2a4877900da3cec6fc80b3051a018c0538a911816301470088290a321dca03dc07b10ae1cec03d8033024a0c5c0ef80c500da00cc03d8d4f11150316062807b18b90316062807b10ad03160348317002a07a43bc8763196201ec299844109d201b40ef80c506fe3b64019893d1c1215243a98849023e07b41dd84cf1112317c03c8c59081a3c4c1bb84690cf615cc02782f90c7d01ee034831702ee005403680c5035203f403d8805099207743238d0a80f70d5c24383830ef232c43bd878d111200cc03d811f01aa132468281dd1a16121402a834f0a56348c0c980e30bf209ec11a822a81ab0d5c24383830ef21d8c3a98889187231c41ab848707061de43b18dc5077632c4019807b023e3b643c0878918ca10341bb84690cde19ec06a804e82ef01a418b80c5002a07a43bd878d00da054c282817682f30ddc6ca4177892206a20b9c3ed08de39e473240c5818a215c0b98177018a20140598aa7062e27b403641778e7603141ab831700da121c0b98d1d07b905ce0628a0681ab168c35b40c5862e01a400a80d5018a00cc092cdf918bd031606a80c501661fdc0924131844200ac3bd87790e561d8c0b984ef02f1049662e8d4f18b1048679e806c81ab031418b806d006602cc1ab89af1bbe3cec08f87790ec6371418b806d00d2005406a80331bf204840928c7082430c5c0368069002a0eec06a837f024204963348aa700f1048612d8c6481ab00cc6fc8c0b019f30246a78c04818b01a418b8015018a01a418b80150066167c4ab84d503d21e04375877b0e561c2c0a9806d0a921de46fc80a7180503160f4877b02a61e3418b806d01661414062810d00f1031618b806d03d21dec019859f12ae133c3be878500ea070c243859f01fa031425883b105f9031618a83110756015427a8f328167033c3d981df01663a2401980d5019e018c18b823f14ee01e40368f3b175603145d681e90b3e37e43bd8bb102a638044148b9f0a320c540e68840818b3ca405940a78bfe32c4019805d061200ac259820f08e207e4062821f035a05dc280801307a2029a059c0cf173a035403483170f7202ca06ac31703be033c0368063175e03540ee808716aa00cc79e8bab14362ec46fc8bad097e2e7c4fc8da9009e32c43bc83f481ab077c067831700da018c03480b30f663cf45d58a1b176216643a987671005033e399844503be01a418b80cf1d1202cc0f4877b02a623d404381c316ce04c45b540cf80f21c0c222873306ae0c240fd8e1b07ba34cc1fe83fb010e09cc0e680e714c229745bd82c50ef61de40a98735019e035475e8ebb0382049409081970c86129400385c1054a08743a641fb80f21c0c222873306ae0f74043855f14c229747208273039a1484073877b0ef21cd406780d5038204940908197000e07ec10e82a48eff14840e4862c888b1c0c3bf844510091dfe3e2870303be018c3018f0900f21114043809316ce031c311848d1dda2dd43878a1b0efe33d45bd47c5862e01a402181df0c061e767948c6a8e671114381c31700d9180e744837f1a96341426481dd0d3e10b42188cc30c02180c54f855d0a4e1b8479485bc8853149c21487c083bf01a418b81a900da00545d481df18ba07a43bc8cb119a2215a0efcba9062e01b4073809300d20054031808716e6334409181df0e021c0c62c87170ece32943a983eb0fa2317a0fbc4d303ed06a61bf83170e7613a43ce8733175e167c0f487790ec601b40438b55006626bc79d87531c121524424811f17562ec40f683bb099e0ddc0d48f128c8f015432347b98b3e07a4259877b02a611c45cf479d8e662e7c3998063062e01b43ce87b3810e2d523cec3571bbe1de4658877b0f1a03f40198f3b1b522eac5d887d107d620f23afc59f0b3231c239fc48700d91cee034831700291cce1ab80f181e238820efc03303bd1b0e1ab879c8a0b121c28245a59a3a2daa282c59f05b511062cf8c5c86970ddc564421186ee0d2a0adc40b06a902061bc8efc802b010c0368081002a084459484c306760c4c1d58db302da056c59542d985f2246212dc377081a3592108c04301022c9400ac2d900da08442208033002a0d5c7948c1d175a222403c81cd04b5110679484408923222403c43dd810e2daa108c06d04221244794835707ba31aa248cf29193200cc79d8c931a9e19045dd8c9b0246124440d421186ae01b410880871e522e441eec5271a96132468283dd0a2908460438b890b4a2e1a040c0430422020428289768c8f064c10d87128a0b01b479485050066316c243801518da165469a877b0ef21e340a98cb11b522e8444482db184914161ab830917262e1c2ca8a9b090e39fc5ab877b11121e340a98b7f05b70b6c3d983b281030844021835700da14140408b4516a22ba43618dde810336cc5a98b4701022baa30ecda91629141603682d91e5231ac24383570612352c2648d0501ca0eac3af8ddf0e0e1dec2828c6d0e660eac0728b57021a2dfc06388b485b33ca462d421180860c240368647010e18742438211165a34d43bd87790f1a2c9c6548b1909860cec16c4647810e2ca4036861d090e0844021808706f20d5c18484c3165a165454d8d350f021ec4579833b007206d409c840d0626015c257883308d207b4436461d810e2c92108c0870421))))) (q (q (q (ReplayFast.packedGroup 6 0xddc2008a0f092a19743038822814b0dfc052807700be0232052c05f0e0600540528ae3164e1f04311840715e503460ed8eda814b0dfc20087c10119005618b8703002a0344019805f01e202946fc8b530b3e255c26a84d106ae2d246ef877d0f0a26bc09581290ef6121c52a8a5700ba0c240908b1c81e302940688033062e005402f81fb062e1c0c10e8014814b034401983170e06005402f837f01e23cec0bc8b47168607a449e87790246029457c4121824236d41f7813102ed05e638180d106ae377c3bc82870066017c79d837f15e62c9c052c40d014903c602f8b2501a214cc07840d1862e1c0c00a805f06ae083c5728ddf0ef61c2c06881a915d9034602f820f15ca087c575870306ae377c3c187290efa1e143bd878d091a017c07e80c7076218cc41e8dab07c6034408f83eb15de0eec0bc421f8e060c5c00a805f041e2b9410ec53306ae377c3c187290efa1e143bd878d091a010c0b680fd018e0ec4389883d02c6184473085aa841f017c592820f0e060c5c00a83571bbe1dec385805f165a02547858df8841f083c3818317002a0d5c6ef87830e521df43c2877b0f1a121c02f837f043a127407e80c7076205dc3198e1d1cc2058c3088609023e2d3c17a863b0eee251210ec37b0e060d5c6ef87830e521dec3c6848700be2cac04a80c7076218cc41e8dab07c2047c1f58d97009d083e293837b0e060d5c6ef877b0f1a019402183551a0a0fac1d580fd0e8107ee6fc8b4883f3167c59540f783b603da0fbc5a7070903c602f835701e22caa0efcae30c562ca20e0c4011df5056e295815a835b017c59640a787460f1a021c043014e017c589417787623cca098c60f0c161d22090c3f10a49010e02f837f1aa60c5c036804302420d5c23f83830ef604c401680a700be0c245718a4d028a0dec0bb81c11a9e2bca0bbc31700da017c053835708fe0e0c3bd870b164e3c3c36140f18fee2c9c6a780f115e5010e021812106ae11fc1c187790ec6029c02f81ad00be010c053819715c60c5c036817706f20194021812106ae11fc1c187790ec61e043d8877b026200b4053805f0612293459681c109a634f457983bb081a04e423483550cde14642b541c18f1a09543d6851907560d546de831483533c3c6fc417782ee029c02f8b2682ef04841ab847f07061dec385831702ee1b0a090c13103520484053805f16490486053804300be0c5c0e085990b462cb4027864102422c9a0e0c033014e017c18b8a0b038201b4593814514350706053804300be0c5c036848d07161de43b181ad8ea62cb20d4c131014e010c274805f06ae0c5c0d4858f0b32168c5928ae3165a013c032852706f60e143e08e010d9a0fac59389830cde11d42248d371dbd06a6053805f062e01b4246838b0ef21dd40d48065035a149c1bd8355164a38042038b2712ce2bca0d6c065008600b405384e900be0dfc18b8b25149a2cb42698cdf164e0de420083550a5237942708ddb009e16f44f889a68353029c02f8ae2832f166459641778002003440e806c801707a43bc87630f021ec42cf835709a6146c6fc8d3d0ad6110c0054131814e010c02f8b2b0b3e07a4259877b02a611c458a40a58ec637141dd8cb11b72047c1bb80a4824b360c18a40f78b4e393206fc2f3127d033e11081050009032e2fc83b88087029c02140c586760dec032830f06220edc25a881e81671e9c03640a7862e390c0364043862e010a03dc40910ee396a02fc07b0166043c03a81c3018a029c0438b7b14c60c5c036828d080e018c034837f091a031c06585331a96154c6d98f0900be281c1db8de500f216641178355044203ec1be80f71219032e5bd8b79058a165402c877d09621e1418a83111cb60eac02a8053157a2ddc1f484fb114d031605380b300f6021c18b806d021e101c0628b791a96353c2a98f0916ce2dd41db820700f20ef42f040c5862e01ec03680a70166021c0638a6114ba298c0658f29018a2dac5bb831916e9032e18b807b00da12341ab80a7010e2d9c2d2843e814f032c03d80b3021e029c6a58533080e01a41bf831700ea154c6d98f0903860edc03c822f00da017c79e80cf01f603dc06f85a31dc6013a06fc0df0442243207bc5bd0aa2372206fcbf903ee302a067cc67180a0a5c60d40cb814e01ec78480790166043c6a5831700d2010c03685270a66101c2a983b7045e032c2c785a3009e345c185885b088e033a065c0a700f63c2403c80b3021e01d40e18d4b062e01a4021806d1a9e14cc01980cb1e36033c0b2848d02620e2a06ac42b0ead032e5058c1a814f032c06a8c1f014e31c43af81f6814f032c053831700f601b40598ac1018a216c63240c5911e3a24146840700c6031206ac0cb0f3a029a065c07b0166043c0538e8900ea070c18b806d0066101c065841506ae0c2479d80d5127a07a42cf811f0ef61e0c2a4895701be1ca41dd84d10f9a01e407b846308d6125417c8d4481ef17fc0a98aaf183614846da853f0a7a18841cd83fe81ab029c06a8f29183a03dc63640d580f602cc053831700da00cc79d8e89051a101c0318f29111e2ae463180c59ace20a40a640a7814e01ec18b8069008613a403680b3021e01d4019828d00c62b04246885b18ca0314638875f0eba25aa062ce01105214b40f183151b061bc2053c07b062e01a402180330b3e) (q (ReplayFast.packedGroup 6 0x13ae0cb86870d99138617381a686370d9c18d44bf931a22ba252c0c90ce90f1e2048a36830308940c083c68923132428a448b899207da18cc48b063224ec359891a86331ad418c448b926224bc358891887bb36dc3cc417b86e600fc1ee80570fb605ec06081b285230a4461844898dce1ebc36f44858c321b7a231c90111fe1a6447e43858aa20e140c9445b8dde25621ffc28307fd0fa61f4804e88b30e940124447913a211448e4445881a11a2221cd1103ed0a26353828914561ac44f342898d561aa435189e485070a0c481890f05122412220c9ab0d1e26b221fc89b179a23e21ffcc31187a122c1f443fb826e24fa1f4c9b51e3228ac34a89e487bb181c67d4293909e13dc42841a7834e08042c4428b8d3a3384512869b13c50a16142897d052626f414589ca87471a442768a390d2e1a8c4f9428585ea0a144be425d859e0b3412e8d00868718dc13d42d180da310c3118ba484eb0eec22441f784ea0b440fb427587d209d40fb80d305a22ffa13ac1f7010e09d217dcdb318890b46032837b0a4e0d541a483fa854b023c012427584ea00b40fb8065087e07dc13a8cb906f6019429382ad065e0d545628049073e06da13ac1f705f601940698b2100520b4450d806d005a2a8c62082750e3e121c152831506863cb2168c0d300da2c840148c431c4611f41d182d085f7149c64b844103ee0dec29383ff01a603746208b211c46121c1ee82fa888307dc06e891e8827048c4188073128107de0fb808d1182104a1ffc067007e1f541ff83548827018c209843f86e60cbc1908a348827149c0318881197200fc156832f073e0f243ed43ff8e7a0cbc1908d9a87c7031c1f143fd9e1e38f21fdc3730a4e0ab439e882d06a90fae07d8cba83ef36cc0fb43af8906031c2ec41af95aa06bc53c42d986ba31045478ba483ef034c61f80d316de07dc03680d3028a2e941438a1b0c46310a0fbc1f701a62ffc0698aa707460b645b743a387ba2c8216cc35d00da019c069848d05b23b9c50d84a1142a0bec59042d987f631043bd86f51d162a9c59041f781a630fc0698b6f01a607140fb806d011a018c1438a1b00f2310c1f58ba4850f31041438ba4838b2ffc03c81c5182907de0698bff01a602345b78527192e0e8c1d78407021e154c03683fd00da123416c81f700f10b6618184a105b107de0fb830b1dc10ebe0698c4500da36dc24e806d01a60fec1d783fd81f601e21fdc64918810ebe03c83af044225ea1d7c06d01a60fec2d3877b0e560ebc60a43fb86060be40398918875f3ac41d743eb81d61f244b943e981a630fa1e4c049036f33bc42681b704720f221f0c46f07da20ec73243dd838e30521d7c221075e24321e3c0bd049d0ebe0b281c5044200ac2f143ad875e0eb21d1c22f0bf2131418a439b8442158439688370ded0e163148d0e81bb101c3e040d381a6037218cc6af1239034e069831900162c8c0438b7081a70c64005852700662c8c0318e0101a6313c5ea8aa7025a355c618870501f60df63938cba81a7002c29383191646018c7008c4f00662e9c68d87010e2e2f547848c3101a6305a12fc12d04bd0d5e0138e828633002c5ea800b01ba149c0a28e01189e216c1de847916e2219c3e08407174d0c5e108845881bb36cc06e42fd8052354206ec0dd00163132152cae11bd22e5212ac85b17a9037606e800b17aa002c1b1803313022e9c6a783d7189d037617e800b16e21f041f580dd00d2149c18b8e35054a013c2d382550352155a17ec00b16e21f041f580dd0a4e0c5c71a82a5009e169c32d82550aa90a962448bd484ab345401c87c100ca12dc15287bd04a906a629381a90f810a96293837b0f82345446a86cd0c6236f46cd8412852f040479a4167826a04dc0b388610366221a12dc57d08b612ba12ac3a7004908ae0528ccb1a09083e46d820e843f014c33a421d8d7a3812107cf210b0d07ee13288de83f3019c6cd835483d3002c62941df85f22f520d6c18f034613aa0d4c4c91a0a24d42aa41a586f601942be868705e61ffa0bcc7c114fa28f206ec00b01ba05e20cbc24311b61e7a021cd050a4e333c021417996e2022c57140dd811238fa052c52703b6158a020c1a50081002e18b83570166002a04cc5550ab6163c0e186fc80bf24cc48c404387720e7c3e0400b80be010c794800b00ee077c06e40158a760a746a2400b814a010c79480dd002a017c38182c50f021e0c3d88729165228fc00581ed164e12bc08f813905562bca00ac05f15c6026400a802d0086017c0bc8197165a166c5958a4d1652013c26485b11a0905e602f8b2b01ba017c6d98179164e337c5944179808634140328015005a017c200837906aa29346f240dd835a02660218f2900be026459440a580be25da04cc05f06fe023402f80a503f205e400a8703005a010c1ab830900ca0dec4478b2b14962c9c1c4877b02a6026403c8b15039a36d41f580dc81332934593888f06f60194184831701323a6a06ec02d06aa1464296853d09620c5440f8a4114a6291c06383188133101c08883550a5a204440f80990752361c06e417980be0dfc0468015014a00b402f80651c0214640bc8b2b149a01e458a81e9105207343bd8f01062905e602180a506fe019427480150e0600b402f80f10b7e2934027893710520c5444c80c70c1a048602988e481e3) (ReplayFast.packedGroup 6 0x2c8c11f81cb0cba06f461f847906be0ef407c86e5018e009c22586f70df22e9c386872702221bc465d83ab023e37b405141cb9646287c62641598b2221d2007c1a704c2003c03c823f001606f40ac8b20837b09f404681a3039505660058bd31df22ac201bc605064d00d639e832f1d3a1fd41a684a70fc1003e130807916462f5407f8cf700de1be439389b116e2003c0d1822a801f01e459180ff19ee01bc37986f90e4e26c43b186fb0e7230fc1de800f18a23ca419d81eb1802083c187400f88f22a9455480791a8605640078037006a305c0de8d4505ee39ba130c07904c20d641ee82931606241c592429380f2002c1498c4117ae2ac437a877b071234d42cf82b284c301e46268b2317aa0fb467b847304c10a4e67b82928567316c65c8c5e85270fb4237826085232ca465c87ba851721fc3924289836a2682141c64d04ef3a1c0f1810f050609dc6d781a88507043c13b8d311bce0b2c05c89b28013018c156832f04e60c44043803f00ea05fc0c28009004a213435688f1145a3b2213ec2ad076a0cbc18885f506920dcc190808d00ca36b2100c5c30b9d0026156873d065e017c1004003800600244ad42759c921f2c3e74273807e0e841ce85eb0049083e110820e84d3017c2ee8373102219dc31484e10dc509860858e6b0f6d096e1de88d914460f7c508424b8b923c9211dc49d045b11e450041dd99de0772115c08d055a0ed419783110bea0d240328d151a1236b40e54229858e0a42107c3b7040e08bc4bc420b9296235c3a8839083b704141cd41a984c208b402b41a7989e069c63281db18ca318c2cf8bd90016310c19782ad041606a47448c35091a03ec500842d124d082e00589a31885076e0468c63164e214c602800b18860cbc55a823f035224dc0ed41a98016310c197859f03510806582803f0bea1f6c20881f7807e33bc1d281dd92d221320edc08d03970cbc6bf41af99de0c4a0d6c30701a5069e62781a7035a2f64632800b188632e46338e9f1cb63014258848d0fe506b6632800b18860cd465c8c670b2a06a624e87211401069e627808d0016068c62141a58d923a2a0d1c33b03373a7c1a041938fd63a2a0c7c04b19de0c9a0c6c66b19d2220a08dc67108ee046a0c1c4c90451046e3468a290f5634bc08d828882fb2644341863106a905e618182f913c505de0058c48808b0dd4022867106b211ec3bc81770ae21dd40f684cf0f9e38c4194417786ea01142cd847b06ca19c43c087790ae21ec43ba84cf10e60ca41a2827482d30f6c25f415b8d3a0a2c0ad86b30d4228ea0adc28b0d3a27bc34c89ea829b0534628859718a90536524859b18d9052e1a18ceb00ce0d5208dc6890d0608d42e286148233120c0bb407b881601ea07bc4e912a903ce201814c81bb100452f40d38c0e1ea2065c7450d49010e2048042814b14cc21e409d84a6082a01ec03d033502664758e7280bf092c02f40239b66008a02fc24704022bfa021c0970785008e06984430132008c02186590b4e07dc0d481f70086169c24585271e460232021c1f71a16132406984430132008c02182691a4a01540c9855101ed010e02f80d30886026401181f7013a019453e8a1b04561544021409d83ee017c6a78d051a160cc424580d30886026401180cb0cc6286c215827d013a029467e8c81176e30ac61e82730525032e0fb805f06ee034c2218d0b0916026401180cb014b154402a80a48197149c11585d30c4e13940d340a586ee149c0c9818d0be61f7c010816902b6115a02fc1f700be0154685405f81a6110c04c8023014a154402f82d103ee034c22180990046029402f8d4b0c76163c0728c3f188605cc620405f83ee122c06984430132008c052855103261ed44238d230a4e0234032837b0f820694754805f03960e14027807901ba10a4211865f08c6293c0798a7880bf064c3da85f301320344161804f093e1d6402f88131546261a052c48b01a6110c04c802303ee149c052804f1e46341419885f1019610c4215831901ee22cc11a8e050516219408284ec81ef06b462240cb8cce126c3ac8627051502660168ad08047110c0fb852701320ddc01180cb0b4e19ec17386cd0b0603dc2ae81a314260acc0c740cb804607dc29380cb03ee008c04c8119007205e46bc823b060904660fb802301320ddc22181af0a4e15640ed8301041d032e2ad81db0605008e04c83770886149c01185a70cf61b342aa4023813207dc293848b0a2a077408d80650072286c6bc84a30046336c6a7855b14fa1f0413f81db0306096c08c814b07fd008e04c811b00ca286c01c8d7903ee149c24585150886034c6a7855b14fa1f0413f81db0812341419880230195046e0fb85270916145404640cb82fa0b540a5811b050613f463b40238196008a0d7c58f011a353c0fb84c709720ddc22180d30a4e018c50d8355042210241e38a6515a606bc541449180da2f9a1f4cea91af9026604c85a703bb149c24585548133110c0fb80d307d202640ee82d19d0e0b4461f409987d207dc27781db011a1244293844301a60262248c4b9098e153c45c4099987e388c61f8b2100f2041404c43e983ee149c24883e889eb30fc5b782d917a50fa60fb8527091613bc0ed808d093e1d641818d050aaa069419883e889df122c293855a839701e459081cb182913b659a847b1665))) (q (ReplayFast.packedGroup 6 0x306c0c98baa80e701cc0728103130a01e2039c41f125e18ec039882e835f0e444854179808a31c41c8804506fe05e404381af05a22d2a0bcc39102f208361bf82d482f30e4402282e7090e0cbc1bf8387011a1dec187818f0f1a0eac00487ad0d1a127c0bc80fd07c224bc0868bbc83730cbc1878311007e1f8419185090735064e0f88acd0ade30d4337825082cf001c67f406f846e23c2022c0450722003c299837f055e0f741c3877b0f1a054c0c7800900de1a3462f8c5916e62f5c24f8671025a253447b8a2880df0dfc299818f00120cbc18783ab00de0834633406f8a660cbc1bf8311031e12c41f38008808b14cc197803f006e0dfc0438aad099e01bc0768357035e0f741c38009058601146338c5f00062f7a022c37f07ba0e1c3bd86f51bfa016c29980090d1a127c3c087b102a600b428d80451ca215b41458bd918b2301403c81ed07e63a2c1f387cf1756070c258816680df021c0dc833f06b62cb462f8bdf1d46021c596848d02020cbc556803f00de0a5c0c986fb0756373c39c875b076506e6043825903722f5c7678b248373165428d832f155a133c043803f054234d43bd87810ef21bd43d8856d03da12bc040811f078606e4037885f13a10f0e5818d5d15e509660438b2d18be2f7c7518087165a123456283bb065e2ab401f82591d16163c6e786fb0dee1ce43c283b3065e06d4261875b0512145c1d583e4876730840328c0b1b16380c01281ed011e12bc040811f10562ec20edc68d0011063e197830f062200fc1bf85bb03b6140c0c78056835f0cbc5568ac5007e0dfc2dd850d035d0e6e6778056835f140c0d7805687230cbc01f837106460f0448a4389955a06dc44b8080870b0c1c1dc8531073e0d521b3ce8707490d5e1ad835918cd0b461688008868709c46e040158a3616542468d3500b21dec3c181530e520052155c12305550d060eb8356866b31e403e40eb81d6048c6f08a210e010ca614c8ebc83a7074c316401b861e043c69889751b92379c6ba801b1c8d0c9e2cf838a863326ec43a4301844222a217bc3bd14e90b9e1ad8c9e806f181c01b42dd88ea2a8216ac58f0b360022168c3f50b360112161cb2d008a2c9a150c41506fe0a82157c37f0b1e168400442a1890e28ca076c37f0b1e205c07640ab827202ac4d4422b9cca1dec37a822a8527148c2e5427b898a0a4a0a5c27b0c6a052a054c09301510a4e69d81f88523167c0cc42838f5a35ec1c9427d970a008c5c1427781fa2c041d9426980163102130c32f007e3b2415082ac84af32e401a41db8a221cf2082c02703b5003e1ac800e8143088408280a084ab00942eb816a8477079c47c420f8b7e008c2de41e98ca6198406986051d9106661d8847f033106f60f88b14836f0c8c00e8458834f090c681419b9b660cbc156873d007e13141dc839d04e60d341914011849206da007c35d171d002600781a7009e08fc62980ed17ba00440318ac10016311c043803f065e0ab41a4873d076a0edc2e686230bba2ebc326810f00123a7c13b401197ba317462981e9188e021c19782ad16f20eac1f6847d01fa12f420d83e100221e2c12b82af06e631c2076c1a7001e314c1ac8b2b0f4e2f72018c00b188d003e0188087001d00c6007823f009e069c01880ed08ea066c5ae8a6300162dbc03182ad0e7a0d241da83b7096236b43118b7b16aa01640e18e86833703b411f819b025a11d403181bd007e0cbc156873d069217341da83b70962083c03a800903863a7c65c8059158e1774311864d04ee2ec2107c10f00e610b421881411282253429c8950837b002c55181bd188a04bc19d8f291cb612d4421830f076a188c43b8283174906f6005812d08ea0d643f787830e5206f41f58078837b3a245ff8d1d1829066e23a823f150201b403182ad0e7a0d241da83b7096236b45ef8d3500b21de40e180751d0e03943e48b9481db2f545b88255187e11e45b8812d1556018c11f82ad06920ed41db8dad018e315407680750386002474f81bc8013002401a40ed81ca043c29a8ba6806300c400583dd01da1274620832f02e6083c15940ed80620f740d380ed093a066c197817316ee32e45bd820f8b2a28020cdc031034e013c00780ed0336083c65c812d07da386c79780fd09f1083e156873d0bea0cbc031803f0b9a127411f827304d2373c11d419b96ba017424e832f04c103b61f6800b16de01b460a85211e5e17b2018c00f034e2aa45528bd5189a2dc423983ed006204b4618819b187e12741078ba7028203b420987c9129a14e470f420f96e2222460b8c01006a072465c885d18a9066e184819a837b300442e8c1682c332c44258c1880630d9c23983ed1cbe00c43c5851b1e5d00c609683ed1cbe040c3c5879519621dd479787291aae00bc03f844d0a3e05840188e1105ba2bc20cdc12d06be0fb46dc87011b6a305a059cb7718da30745cc8c06801f069c00780b31606051423e823f00162c8410781bd065e2c94046849d07da2b14556887b051605cc18f8b2d11222ca2059c1a7001e0234059823f037a0cbc0cd832f08ea09f42cf8f1718b509f602d849d0476098623a8bd707da05cc5ed8cb917be165414541738b3e2802059c3590165000e080847d06b2096444681730a6e000a115c52100063bfa107c59f0521072e0058b20801f003c02781a717aa) (q (ReplayFast.packedGroup 6 0xb45518bff02ae1dec78381530e6a2e94086840d182a07243bf81651c323114138833b1cb621dc07083a1061d055e3f780fa824b018c005837f005a003c0118aa31882044c2008e0102f220a421c852d06760492079c00b06ba055c0e58f2901e61d3c62240f381e61e0c39480fb0016059a079c7830e521dec0a9878d1e5203ec005817701f6003c031800b005a2a8c6208829111e3a0407982ab1749055e0e580fb091a055c0c7800b00f21bb460a419380160a1a0c7c0fb00160cec136877b0f1a054c0bbcc450a0a01e20abc00b02ae310407d848d00160d741bf800f004605e41578177070d05e6005802d001e2a8c75341578016310407d835d091a0e0c031800b02ae05de3c1872902cf01e4621812d07d5055e1ae83830ef6054c19d800b001e380428c8bff00f2074c62240fb80ee0dfc03680ed007e0cbc00787db01f61ab404680630622077418740fb80da00fc197800f0fb60f04076803706fe00b406e808d00c60c442658dac81db003c1b987e109ba32e4197837f00461fd203ec1ef00f902de4378961016901be137884c80370ec41f14015876208840638276801f003c03780ec801f0054005801b001e312200dc01b02ce03b200dc0b701da003e0078f2906fe00b4197803f06920ab439e80a900ea00dc1da81850a1202345828e871d92018c00d81f681db002c00a8c48816f02dc72d833b061e0eac258801501da01e460580c701f6088400287110e5e2b3461040ed802a2f7a05bc015006a05da054c2ad0e7a213425d801c802b002c00a40739a7208bc1db8314802b005403780ed001e01cc301806d091a05e41c54073801e005403780730152021c036848d01da0e2c3bd873516de064c5ff40a99e1201ce036835b0f4e2c82037c02d1b66003c1bf832f007e0d24156873d1a2201d401b83b5096e2fec046805980360074008c84d0a123b240088260803b0cbc00e805902ae02dc11b84e304c1016601f8ec90646340c1a6806e802b0164623800f00e602a47448059031e12c400a806c831f003c03980a91d120164076831507561d2c3bd878302a61c2c394806d00f2305424680c701f635140e68329000905e63bd86f500da1b94590407380b2311c0078059015205e402c800f0152068c0c78087136e0b143bd815300e62ffa0d1cc471cb612c40bcc179031f1f745ff41798ede01b2054c059188e01b47678b2080b30dfc016800f065e00fc1a482ad0e7a00dc1db83b500b23ca458285bb00ea0234744801b00121a3418186130942056c3d18689034e3b2200dc06306e218a40db83550c6a006a03ac06506ea0e246bf4059801e0ab439e837f005a00d4054808d00b20ed4197803f006e21dc0d481671872078c03a8431085a040c10682dd031e26644e182a3144d059e00782ad0e7a0dfc0168035015202341da832f007e00dc43b84b5022607a44f48103031e076c250410380c60d2401f832f06e21f8419183551b1618d43f4801b074902a639e8349007e0cbc0328375158a2ab40d18355078a362c28484db0fd221341d280c910aa020202cc00f006a01640b3802d065e00fc01b873d096200d40818087055a0eac0f180751d0e03945ca817916b602a45af417997861f744db8b991791059e007802d065e00fc01b873d096200d402c8103002b005403c410391ea044c0e1896d13d1016639e82ad076a0cbc01f803706fe00b443b84b1069202340328375158a2ab40d183551b16029431787e900b20e942358a3080e712cc0818b80803b00746e385ea801f002c0078c41001601cc0078c4880e7002c007807301da0d6c39f8e6681db16540b38c4680e7003c0398087164101ce007826900e6003c0bb407380e6003c036835b0016059c73f80ed0e7e05e20c9c16d038a2e6460a417981fa031c1d888b500f103b6076800b16dd03b6036835b0016059c0bc8ed301d905e6005816706fe2a9c27a41678b320bea076c00b1b662cdc4b2877b0ef21c2c658800b162e07c41fe4073801e01b4007800b1892002c0078c470016003c4bb8b6f0b2a121c69a877b02a61e3416d800b01da01ca0b0c7d90bf903b603c888905b101ce24385951a6a1dec0a9878d05b603b439a800b0b2a2ffc08181c300e601d2081c51b173218b461440ed8b2a002c7948e5b096201640e1807505b2043455b8c0e80e7071408682d8808b3a2c0b387be801f0cbc1c880451b6635fc0078bd7001e317c0228db3001e01cc2cc8c5a816706a4164407386fe0e440078b7307ba316409681610fe10116007804518b9003e1c8832f06fe01cc034800f1b6635fc046400f81660e44197800f090e01cc0348391008a0b9c0768e6680e70e441978073016636cc6bf807317be01cc0598db3020616645ed410380e602cc1bf808d065e0c440d783910206039403a854f040a2d743cc88cb1791040e03982ad07220eac1f08bd8816701145ee407387220cbc0bc800f9b6635fc15683ab0722003c07e82b518cd003e1978311098a12dc016803f006e0ab46d9837f011a018c13985dd072206e4688800f0b1e166c2cc804f18c62ddc32582b7105e1cd40e180b2801f121c15683ab0722003c1c3877b0f1a1eb41978311098a12dc016803f006e36cc1bf808d00c609cc2ee81b9035e12c468880731e3a153c03a80e507c21d041a287810f621dec3958c0516ea) (ReplayFast.packedGroup 6 0x5cc34f81dd0ce6063a008c011006b022c0844011811600d40cc80630abe0044146810f080e154c1da801d007e0cbc39e803717f6173402c401d82e609a40c7401180c6157c061803f065e1cf415682730b9a06dc00e83710021030e0b981bf034500d606180350116157c2dd819906d205cc269875303ba1d943b5851b0b2212cc3ee81530f62099c2a1856b0c12183431d866f009e002424a86dc8187022c0b3408d818e0c02037c06f1649011e1b580471ca901be07d808d00de06f203fc48f119101be57180c300fe030c0cf8e7309ae0a24312833d0abe051403787190baa100c349406f86d62054027848f028a135c2af849300de0fdc2858205162a14c40f886290c5e1102137c4991411067e061833d164209dc2db804f033e1e6c593419f809e123c2af8493040a2c540f8899e81872b8c2af80c30c4a39cc673819f028a0c7a0cfc33306d60c84739855f028a067a061c0c31641067e20085d10ffa12b411b8243033e383c437418789320db420087e306720c4450283b5160a19e40c3845e84170cdc2c541bd811a03ec571826f041601fe19e85b307ee0da4593812d08f209dc1b58625102a0eec0278671089e1e8438381bd00fd09de1fb8b2704bb216c590420b84de157c1148b2b04de0cf450280c704ba163c2c983f7009e2c9c4c18207093204b423c820a84bb1c8c13784c1149a08fc25a8843140a0ed443b84b116260514595833d0abe09dc40a83550c52013c31a848f054e081458a89f503ca01e40f88971085a097213bca050abe0db44c18207040a2c544fa81e503e225ba13ac38f071a2862137cae30186157c0768b208187030c594426d892625d2134c753057a36a2133c4ff1bf61d4a081cf2900c60dc43148102830f061c05f8e8484530cdc39184531ce6124c281830c8007000c11441df8006077a130c0031189096600185ee84af000c762425180063242127c00315ad08ee0018c30845f000c5a0422b80062b62110c003160d085e0018af6841b000c56d41f780062a1a0f7c00318f507a60018c8a83c7000c5f641dd8006314a0edc00318a9074e0018c4c839b000c55441cb80062a920e4c003155507160018b3c8387000c64141b980062cfa0dac00317d506ce0018c8c835f000c64241ad8006313a0d3c003152d06960018bb88347000c5d34199800631420c9c0031911063e0018c168317000c6134185800630b20bdc003179505e60018c7c82ef000c5994173800630fa0b3c0031801055e0018bc4824b000c528410980062dc207dc03101162c0a076ce73055a1cf428484a7003a2132061c7530eda1c1c30e40a9807e018c39e832f015212ec0c2896911260d9c764407b80062c8a037c37108020d52036c5c70359012650283390e46081c4f0403180062f52016c2931791003e1d88108801702040888139068634aa001c003056200b2001c00306fe003c011800b009201b4018404980160122036c087165500b6001837f005a003c011806f00d201b44bb80f318b901b6005806c80df000c1bf802d001e008c0058049006201b404380f3168d01b6001837f001e008c6234031800600c41bf802d001e008c2af8aeb015e09f2024c00306fe003c011804904ae021c59c4049800600c4007855f06fe03b413e4003801e0dfc0118049055e030c07d806d034a000c752406d97b208ac5e4404981f601b40078cb906fe00b401f832f0fb60f1401b804900f635e4127806f0782030c01180f3010e0dcc3f084dd024a04040ab81b3109a099c0b3858f0b3e372c2448c1d0c9e393c1d881cf023a08ea0b3c1990185055e061837f00da003c65c832f00463c540ab858f0b3e372c603880f03aa37f40f686fb183a1ce472b415780da003c65c80c301f6049467881a4824b0a445ed40fb81f60dfc016806d001e01ec061802301e6157c5eb8157056501be1978ce500dd03ee007837f004600b4036807b01e612345eb40c380da01ec04380fb16260dfc581800f004600b40798b25090e32e459483730fc2137419783270ef21df43ba878501862c9c24e835902e615e413a40c3807e0cbc3ed83bb006e35e41e281b30186213207dc00f00da32e403d808716520dfc5818023005a03cc5928487064e1dec0a9877f162903ce01f832f006e32e449b8034818b0eb43ec407b80da003c076837f005a03ca036c17706760dfc03680c5090e105401880fb00162dbc01c8aa3028a00b4007802302ce163c15785a100f6013c33d8ea11d161bec37986f90e7232bc3c881790eb606d41d580570f5a20cc0928ba482f330545ff8e0303da2254040818b023e2e946c582a51c59059e06280fb0016059c0364177818a03ec005806d188a167c0b3cea103490316007803101f6002c5b78aa300da00b4620848d018a31140abc59f1ced04961bd81391596375207dc0310396002c0438b6e806300c41bf8077001e00b407680f3811a02be1b987e109ba00fc19787db1972018c188830f01a609cc1088cef1d2205ea018c0af06fe003c0118030815f02bc10b80fa815f003c07983730fc21374076803f065e00dc65c802d015e018c188830f099609cc40f83b881e703ec0798125039622247448192824b03cc0e580fb091a0d741bf800f0046049415783870ef6054c0058bff182a1dfc2388b0f18890496092800f00c6084407d800b06ba)))) (q (q (ReplayFast.packedGroup 6 0x1f665c8098806f051450283ab067208fc53b80f90dca0acc37c8bab0f2238dc414804f1b562ea2017c00f005a28141d58007018e009c37286f70e1a0e4c5d8400f805a01f41b7823f00ce1c8c50283390962003c01782c1097600747598269009e2a5455c859d17c900761d58c5b018e1b9415986f718b21e1471b801c805f1c8c50285f506de08fc0338077005e101c1aa83b50a5a2044266805e805f003c3918a050bea12c419c836f047e019c60182010b8e28bc0ea8dfd018e03e415989870b0a1bec37c8c5906aa11ac23387271c6e146429e816300fe013a007c723140a17d411f8067082a08042e38987006e003c50283ab19ae040424184150e4612c451789f509d23a2c66082970de61be431e833f19621c9c027802f065a06dc60d8c05155e2acc47080c702ea06540b1407d805a001c502808d058203b400786e505661bcc03e8c671d7e312203ec067192a01f415a408d805a0ce40338007011a031c37282b30df61bdc397870d18be025478a82b518cd025650283b50e4617d419c823f00ce12d45638c0b18ce17740ea80a106da124c3148eaf00f102360168a0507561c8c2588007082a120c0808cd7145e302c63381d5065a0824660407f8d56150203ec5c71b3901be0ae80e2801b03e401380c709060ec470a8e350f8e1bcc37b86f9067e32c438687270f2200bc40e815f02c6107c006807d013900de197803f06e60c8c156839d1b59003e0b681010906031c37283b10f8e1be4393879102c6057c0078dab083e094c3f6812b1a0d00b60348d528023014c0464007800e022c0088030800f001c008802d11e600c2003c01117922c0c0038bdc806b1054080809480570cf440a401d80fe013a008c011011601ba008c01100de01a46d980a900390046015843b00de0da42af8077039607340ee851b006a06642c8803702e609843a987650ed61da43c687b10f0e15ac00888390036046424180fd076207cc0fa83bf0c1a183c20f823102c1004600881d2806f268c01b8390806b3ca40b38035072205cc4d2818e805700ac0378069035a02a4067c85b02e502a603b819b1a2202a2015c06f0abe07740d6802b0b76066400485910d1a128408d402b9e520cec0b38035061e00ac0e983ab01fa040a037c0cf01ea354c0378db3047e05145268b290e460ce426282a3107e184c2a280fb009d033e06780f51aa601bc1b68db3028a1c8c19c88f301ba0d542a283f7025e009c07c81530de63854469807082a732c43b18da90ea63072097cc4117fe32dc60a40cf81ea354c6d9855f01d901be07a8d530abe36cc067845300ee01bc5908b2905262c9a067cd530abe114c5028207075603d46d987231ce223cc19c812f02a6009c06380f9019e01e40818c4318c631640df82a102222eaa081c0c70d7d03d607a8145047e354c2af807702e201bc081836d067203741aa8f1501da067c1fb81870b71067e62082af18b5040e03b817100de03d46a9855f0e460ce422984b1020639c401380c701f206f40198d511abe2eac6318c651dca0a840888cf682e303d40a28d530abe1054097836d0e46281451784cb09760e12097cd530abe1c8c502833908a639c41d58207025e335c6c2819e81eb354c19b82c1028a08fc2af80770e46281425880f500de05c41b6832d01ba0d540278519091e09e41da83f70926140c3f18877040a27d40f2862f12e2265c2b4899c84f33174601859301f226520f8c625045201b20b8c2c10abe114c06380f902e200cc6af828c82e303e45ff8c4718860ac46fe4103856e310207acd53140a0eac39184b5098212c41608145047e105418383b901a60e7c3128279065a24e4027851901ea2cac58980c702e103d6196804f0582040407a810300660cb4027836d082a08fc1b4855f004e385465986fb023e119c23483e705da07c45d7410397fe040c62342799aa608fc39184b5140a105418380d30c4a09e46a98a0507560b0466b828c856f031c07c80331abe316213ccb21130609e459342b586da3312146cc05051a306a00ec01d033102a620a80a8856703e437282b1825a0df437c42a586560f0415241f1866e234418784b5098208041dc83a11d6d001e1b481f10e36073c003800106690abe6c287528557009c6a842a7818e1e5c1c9406d8656395403683108217042c3228ccd1d2902b61f983f101590a96582831085470db449c87468543134c4924293825a3bba0b8c0fd0a36164c31e8dab0f261e3c233870d1d9614ec0b880048523334c650411b8abe046a079cd1501e5006e241801a851b0da4149428b86be36fa023c32b008d02be46080ae8513022c0114287881e394a13ec5e7004509de2d4802284e7019c4dd880d00c6039c57d8065025a2b7a109c7d507d104c62fd81308303084c0c04269876e207a133c35f10f907461bc8a8c837b0da462386c5182906de6218c4715ea3052016cb0317860da4016419f98c61d4c6214153980a301c6a08bfe825f2ca459089831a7d040e2c9851b03aa2a6207dc5971419033e0e885610df61bdc397870d0143033c15d88590141030e23b831a814300a405040a981f601bc008803581160cec18783b51cb612d46d9812f047e059c0e481dd0bba1f740c789a510ba05cc09681030359004600880370069016623c8534806f00dc0458198806f157c054808b0392) (q (ReplayFast.packedGroup 6 0x5c50283ab001e003400e843d00fa006c5ed8f1f08d62c0c5eb805d17ba2f245e18bd30a4205940148dfd06120d8c019810b0df61bcc39c8cb1057e36ec3748e19015a36e200ec017001a0b045ed801b801e00345eb8b03002e0ce4007800d00ba08fc5ee8bc90a42073c00e8bd30066099c5ec8e370036013a00ec06d0c49006e2ce8a98801f003c0458016801f001c0068bdf001a01dc00d8db31e5232e400f8b95005e003c00e8b02805f2e541108157092226ec0498309006621c40bd401f86760c3c1da83ab1cb6130425a84b11e52019c0178a85044207dc0ab8e810bba09a4082823b0222105a00dc00d00ee01fc00d8d5306de1c8c19c8a05096217d475983b50662007c2008493027e0fdc13e858f03223a0404680950cfe2c140f287d3106a2f6a04ac61b10c502365fb8319179d007e03b814106723acc502833106de003400f820717a602345f88a8b15122fd44dd860d125221ac476408d84be1b4a00fc3391d6600345ca86250776007a00dc00d00ce101c6a9836f0672281400d849307ee1f8c0c88828803700f4296806700ee006c540826880ff00341108a4514862c341b78723067228142fa8eb3076a0cc458888110c1a00f403f886b1c0101fe006822106de290c522807702822c2c12f8477104a0b4c4a7403d80ce101c1aa401f801a013c0618bd8803b2f745e480db17b1005e0068030802b006400f87c2801b0054006801700fe045c08a8663007a01dc6d98d530e460ce44798a0501da0eac1da8427003a0db441f83f7027e00d40c8854f1b32032c3a38681003201660d482c903f632fc02b401d800e016400e8bbf055631fa03fc07f002b00f400a407f802e00f4003808d015e01fc006819b1b661c8c19c88f3140a39c404a883f06620234063889f1c1e09ac2b38c6c80ff001c03f81ae815f354c006803d002e001c39183390152023404a40a984da15341fb4095807a005c003807702820254473403d801a0a240068017007a045c4098db3015e008c29380a90672200449c40af802e00f408b800d00460dbc13b8527033602a4391833911e628142ea86cd032e09f41cf87a5043a0d5470381e104fe00640d482ca814b03bc1aa404d80460dbc13b85270416035415c403d801a149c011836f04ee005c03b8339140a09f41fb842d0842050401e404b940a0ce41e48624807b0d54016c80104e6206200bc017014a005200dc241047a051c10a4017801a02940338db3015e005c00d872306720ad441f8899001a02940cd87230a8a12dc19c8a0511e636cc033800701520e84025803d02d6009402680f718d9006e6d9800715860834115822f04a206bc30f81790202120c0638e151c6a006c01686f30dee0fc41f783bf02561d8c3c28849023213542688130815f00340338017015e1c8c19c82b50a8a0fda057c0a5000e076a00bc0a5000e005c6a98a05075600746334017814a001c1178b4d08a6005a054c723140a13141dc40a5801a08fc293802306de09dc46a81f90e4502861d58a04813b07c40764059800e02340638afd00b22d3204ac123025a2efa046c0f901ce2bf203fc3af0349012e707804b02d61fa2022c4790906070a01ac49308020f2c742402f9e3e281403389c90119003e2498f1e801b00340078015800e022c0ed400f801a022c006800f028a08fc0ee81c9005e100470082110a5a063c7538829002a0cec18a817306c600cc01a81a3008a03ac03c404582263a246c18438806b0c54087899b1ab212546c181d90cc900be0068145035a0054067400d801a29340038b2d00f6051411f800f005e20a4502402f801e0034593807b000e2cb41b78a4d028a08fc3918a0504d212ec03e825c802f216c59d400f801a003c0e9808b1649003e0a2800d000e00d403d81db001e06b400a83d702e500560578cb91d39003e006807b000e076c1bb81dd0906031c00a8199002e02bc007401783ba00540cc80c7000e076c1bb84831346003e0b9800f0036013c1dd867b01fa176401681a3023e111200ac0fd018e051400381db04220724241823f1e520cec65c8e5b02ce0c3c0b98877002a063c1d0823b002e068c086802f135100d60458034806f18a40c64035801a1c8c50285f5075612c419c8007165a0dbc5958483028a08fc02e8035060e171c1dc80d3073e18941aa8b210a320c241b18d93164e38dc452804f083e1e4c23385410a7602942ce82c1165100be08f802c803737146d0801a805b356c6dc400f876203f40638481176a36aa006c00f001a31740038c711582051411f802d140a0eac4148c65003b009c07c8102801b003c55f800718e22b040a2823f005a1c8c50285f50756335c6328211003a00bc6238731175e359c1258c1f02da0032017c625054a026200ec00718e2051450283ab19ae319439185f5096204042418abb157e08fc27482c10b5a32e425a8c09188e0c5c01483630066307c4fa85191bd232cc0ba8045018e1be40948195104d003e016802f06de003c11f8723140a0ce40a2803700fe0b0425d801d04d20c841558aa2803b048c20c801c80ff00b4007802f006e048c07481450672281411f836f00ee01fc759804f091e023478a8e0106aa0504210842711d10236502836f0b5a3c7c02f82d280ff28141d5807d011a120c03f408d98060bf4620407f81d21cc41f985b517fd) (ReplayFast.packedGroup 6 0x234346809f00ee033e32c8e58813f0ab4187833b062a090c46d803906f60fec0ff80df010e16341a78ed11be10236187833b13e2016c04182ad00720c540178085079a08d4252408380b600e418a82ad005e021404184a0810b090c03283791af21004178813d06aa11a425480bb100e00942ea89611a0a14c2041c2ad092a020c32e86f100b6021c03c4083805e0c3c1568315011a12541e680830062036c0b94083861e0cec18a808d092a020c02d8039013e24fc03b82431a0a196415688db019e03541718087010a078441740d5892a03540b940cf811a125415680e102e5027e0468495010608ec156830f06760c5412188db046a016c09b82e505de0bcc175809f0d9e033c03b837b010e163408a8edc819f1b3c0c180e2813f002432c84c5090902360278083861e0cec046402f861e0cec0178083011b1a3418181df041e27c406189d313d6014c1ef88be810700bc11d82ad062a016c68a8065009e023404f83cd0286101c14380cf01ae341432c84b7098a01cc21c80d901c6039c2a5808306a9039e4178285153e34b2071c54f0db60a1206bc05b0072101c043809f04760c3c19d831500ca01dc004837b10121b3c0a581e708720a1406b8d6d00e5033e02d8039080e021c18a84b11a2a01943b084350c9a195432c80e501ae0024255858f0bba069c12788750249027e09c8401092a10d40438114811b013c156831500b6019404f837908021dc424a8ddb011a0e041aa409f855a05cc15683cd009e00bc1878315013e033c01880db84760f3402d81ad077a021c03d8257018e014c450842f11ba0a7414c88ad116e062403940cf861e00c40d68479077a252c0a7805311ad027e018830f06760ab418a809f019e008c68286590a0e038406a880b0db20bfc132819901b6257426980e304b606ca071c4f109e6257a06ac23b035a0ef44ec89d701aa1b0428989df12a61594279825081ab277436f868b138e035414782271371038618786db0daa014c06a80db877a06b206ac9db11760f7c4e640cf8676016c01c806500ee00241bd8895010e202436a8575007a0d540298259084a111a04fc23b00b6033c04f84790326087c13185e90c3208dc46d8087079e134c0d9802306f600240a581e70d960a12067c80b1dd20bfa04fc9cf13aa0f441e989e5037622f2017c02f013e013c32e86f10eaa050a04fc30f06761a34061809f0c1a0662061c14d0046033c0cc409f855a0c3c19d868d13e2083c50b80310d1a083c2478a2508aa288c1e98120805f0c3c19d8315055a016c68a803900ca030c1bc8401095e014c3f383550952020405d8025005e0684101816b004603c42ba822513e2013c0cc860d013e033e2ce81dc813f23944e2809f142d02ae05589bb044102061bc806508020d546fa8469092a15fc040868481870c3c19d8315055a016c68a803900ca0f3405680c3043d03160ad8076818718044f885e90cba10cc0d884ab108502b602d80870942197437882ad00f102ae07389bb042d01e603d81a3006203a40d181ad00620fe40b9405b800e0422005c7d702aa101c033800b0e6e1d9c00381c9021237941aa8db306ea0de40cc81731a8606b2005c007154e01ec0c781c702ca148c0848039005200c43eb83ab1dce04442038821001609c40d68d1f01c235d404780f9158a36cc0b981991a86031c35c87648093016c038835f077a11b41f686f30df21dd415f87910516112428e851f19420a6c20e82df018a3832015c00701560224015858f07ee2dd41b28a050092126402785930b2e0d1c5bc4049800e2d7406383f716ea11e41cc871501162dbc5718207077a03e4225892b16aa235c2188eaf0c2e116c50e807913820a644ea402b800e298c11f855f00922d740a2802b015a2ddc057c36d092608a41888a05076a023443b40ad800e013c200836d16ba05141fb849309d216e42a38d710662280a015c00716ba022c571836d107e00ac5bc8b77015a09bc32e8b551ae20eac01382a6815b01e467b80ff0dfe3b92024c00716ea02b4027849900922ddc2db822d16b901262af8453000e13a45ba855f16de0ef42698048815b157c229800716ea19c4346855f16de02bc0568b5516ba001c5ba83bd024e251c3d18948815f001c5ba8b6f077a19c4346855f11ee361c4ff40ad800e022c571806716ea2dbc1de84770ce21a342af80ad015e1e8c13a817c815f001c5ba8b6f077a2d7418180c705f2230c77589de815b001c2038b6f077a19c4346855f0222347c33682ed017624b407c8b5c8157001c5b9808903a5025629382770aaa09f41858432811b1754205808108ca117a040c40b1e6d007600e81dc8097124c025407f8a9e0e6203bc5bb0011011e023810880db0ec4063802709060a0a023c1d3008e0774043803100f601ae01c805d89060ec406380270506068c07e82911c2a06b437d86f701021ce438681ed103a004c10c818e808f076c01880fd010e01ec013819b1b6605cc130836100d61bcc37b87630e1a3c3418e4041810e01ea019c02709061b9450f8e350dee06b41f9870d0156068a017c0650081007e19d875a803b073c0c7401b89b2011a00bc331113238ba007c03d0a5a09a2006c47710d1001e006800717be003c00b801b04ee149c1b7800d03360a244798b0317922f0c5e981c70052195a00dc0170116))) (q (ReplayFast.packedGroup 6 0x961d185df0d0d008e1de80c71159007e17082a902950076045806080270284715401180c60194030400b8116016a001ca050c4a02641998311096e034c1ce83490ca20274025809480030044001805b00463454034806500020724005801f03a603cc41480788017016c01181dd039234541bd806500720004007805d03a5000e0008025005200cc4898011000608ec0e481db018e03e40098de50016059c26480d08027009c00083ab003a063c03886fb0dee1ce438680a3011e004c04d403380b60094008806900020eac03280ab1a2a07240d18093018e009c05187090e1e32bc37c8581035a0de40e0801d00e100a600880e5000608ec012811100520cbc02d8d15004a01a400083ab00ca07240d18079018e009c1c983790e1e070400e88cc80530c4400880e5000608ec01281110052016c03480391b6601d4019837900f100ce00083b500b634542fa842700ca02941aa40298622063c25880291e5207740ed8159033100a600083ab02ce07740d180291a8e139a008c04100b5000e008803302ce000c02d81c91a2a0004032806f06f20702037c003035a008c0ed800107563ca4688819902e6031c23c82f71a85000e001807b01fe00041d581dd03ae009c06383410df61bdc37c87390e1a1c9c0518393000a023c00981a3080e063c0378e188067016c043807b0502016c043811d0066074a008c05b010e027c140816d03c201ec00083ab020a0a040b68001152612c40088310805300a474a40a5839234ea04fc2811a2601ea037c27100dd026e5338de6800f001c5324097800e29a2046c007026502160038b788107001c5b94081800e298a03bc00716ad01ce0038a6e80db001c5b1406b800e2d72030c00715c5015e0038b7a80ab001c5b54053800e2dd2028c007171501260038b80808f001c5b04045800e29aa021c00714b500ee0038a6c806f001c539402f800e2962012c007008d000e043805a8003016c043807b0062000c0008d0503ba01ac02d401f80da068a001c00303a50006000830e801333942f48cd500ad00060018009003e016c197802502720002012c00700b6000c19d8009008e008c043843d03ca0cbc0298025046e010c0b48455006d0096003805b0006007c0238023010e10f40f2832f00720194012802e806f00dc456899307be262a01bc03711560f644c7403787a60f44458402f8156045c47d88f907a60f4444d8ed711fd000600380470046157c02d849d079a021c0f2843d006e00040c5817b005e0612000c1670a42018400081d3039600c40e68173035a01ec08080488003000401481c502ee099c0dc403783c607bc0f4802f808a3622004c0070006011c0048314804b02ec12a88068013016c043802303ca10f401c889503fa007c001806509622584012830f06760cbc02980bb049600242c785750afa00bc64b809a805f127414a81b5037207a45f281848013008c004805b06f601946b2834f0d9a0d2c228889902d10026004868d0186127c3ac8998803f001c017805b010e000c0238023003e079421e803704920c544b0803b0156045c21f402f80b6007c11c802f0a260154189402f805e0cec021c6190bd20c5201bc05300a200be1268249048a08e468a8065016e0c4a00fc0070006011c00f805b1a2a0934021831514fa2c1200fc05b06f6007c682824d049208e40018d1500ca0ab418a88db0996127430c802f069e35a405380730d1a002401b86d10d8e163403b808102fe02d433a408180b61bbc11c801f062a132c30c8003093a021c08b805b007201941678d6d016219d203bc63705d100de00f82ad062a016c68a8d050996000c24e82390c3200bc1a78073049a35a41bd82450072019401b87770dc222540438885017a045c042817f059900de68a824d1ad20d3c18a8d05048a00e40328629006e029413f83a7004a35b40bf82c7010e045a039c05b06f6019410784ea805f016c1bd824d048a08e401c806506aa204404b83a9017e22542ba815100121a34182815a8007016c68a8065062a0c3c19d802f047209141268003041e27c41828073111e341425d884301020dec1aa8811008601da040c23900b60914182820f01021a2425080c48103093412482450472020a039c23900b6091418289f1041e09241268d1500e6020c10786890942056c02740738472016c1228305049200e4032802306f601cc44a89610182020403bc00909421a1c0ad4073849201944b080bc800701dc011868d005e0934124824504720c3c19d831500b6345401c80650006021c32e86f101e20024039808d12c610f40f2827f00a60b2436d86d702d102361bd824d0492091411c8065111e12ec42183550aea14bc4088895012e21e4109407386f601942fb8d010976060442188950aea0d52001c02f048a016c03b837b0296008c3468315010a000c2ba857f001204ec3fc400380b600bc11c824505fe0dec011824d1a2a01941aa803d080a100c65a808703d601cc08a8002810b016c11c824505fe008c01c8065112a021c09a80b903ce04540ce800280ef1a34017824d04920c3c19d831500b63454042849500ee341432c84b7098a210c21c816b0076021c0568114810b1a34017824d0492091411c830f06760c5402d8d15019e01dc041cda703a100be187833b055a0c5402d8d15007200bc12380850106) (q (ReplayFast.packedGroup 5 0x385437c8791083e18ec39386f70e1a38ac1f9802708760034063881d06aa1f1c0b1815f0122086c2f282f504a60a6417c811f05ae11a4046871d0e86088c0b68f15119e1c7c17682c8800b01ac0c8800500b60024391854501020514151400580b6003c346800b0006001c045806100d6004c70a86f90f221c9c37b870d140a0eac24180c7145e38ac20f800502c605b42d5401380b6022c03087230962001c2c7887500a9004602d81010039003e02d8723140a0644005800900060c1c2e380d3140a0cc419c80dd06da0e5c2dc83d508be118414f857a801b008406680148017002c6d980848017002c030805b000e0024035832d140a0eac70a86f90f2236ac02740098006020c029805b003a11b41f6801300b5001e02d81070039000e02d80290056000c78f8009002e016c78f85ad009a0b0400d8a0500b60dbc1da83b7040e10841aa852f0a5a001c006808b087a017c0f282d3004600ba006c097008a1772004c05b0056000c78f83370052245c016830e800700ac02d83391d66000c0148a05040e003400c872300120044033802113760054218842d07aa013c0a4845c801b003c006872300b5003e001802b0052012402883bd06be01cc01d805b06de011c23c844b00ee003c502400d8006016c00684991132281402d802b0052005c24c836f076a0edc103830b085610841aa852f0a5a001c00f82d3008a010c1de80c7118d007e02d802b06de00a4119823d032200dc1828024802f0dbc5028ed505a6090411980c8801b005c02d802b0b5e143c027802900a6016c1ca800c802f00ac02d836f02dd000e02d802b06de0cac19080170a4e09dc13e80031a92108c20184050aaa08fc6cc400380b60cac015801706de137c0148019064639f40014017803e005c008401f80b60cac72a802900560dbc01f8034802f016c0198e55076a0cac18884bb005200ac759801706de0c8400c8323064a39f438c8ce301a602fc00f802d885a00b200fc067076a00ac02d8eb306de00a41cc8577003e10c43308cd9035626ec3fd401f86a60d4402d836f086e18e400f87e510c601b201ac32106460c9473e84dd04d100ce02d807d0057016c19c8057082a00ac02d402980b60ce402d8493005210041b6806b0fc60fdc0c88a05028a20a2014c02900d201ac02d836d092610043f18a0506720ed41fb8191013a00d401c8033028a02ba01cc33907ee064450283b50e460db424984010fc613243a3827b107e01fc0548d990a9a032c00c81150d020162019c36d140a0ed419c83f70322027401a84010b72061c33e86bb0d8e3c540f2826d007a0d5408a8885003202ca014c00b00c1) (ReplayFast.packedGroup 1 0x300620004001c0890006020c035805b140a000c00480050e4617d41dc839d0bb60ce41b68399092e002c06e820101160184008846b0756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24193 : (runProg 6 (evenMask 217) (s24193,get4 s24193 0) p24193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h68 h72 h74 h80 h85 h88 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4150 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5770 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R Z7504 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z326,Z4662,Z326,Z326⟩,⟨Z1500,(R (R (R Z6304 u24 24) u80 80) u88 88),Z1500,Z1500⟩,⟨(R u44 Z2447 44),Z7793,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3253⟩,⟨⟨Z686,Z5101,Z686,Z686⟩,⟨(R Z1654 u88 88),(R (R Z6933 u80 80) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2673 u36 36),Z3384⟩,⟨⟨Z918,Z5447,Z918,Z918⟩,⟨(R (R Z2032 u36 36) u38 38),Z7141,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2852,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u10 Z1324 10),Z5829,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2356,(R (R (R Z7576 u24 24) u85 85) u88 88),Z2356,Z2356⟩,(R u57 Z3111 57)⟩,⟨⟨(R u10 Z480 10),Z4913,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1517,(R (R Z6458 u24 24) u88 88),Z1517,Z1517⟩,(R (R Z2486 u80 80) u108 108),Z3274⟩,⟨⟨Z725,(R Z5149 u36 36),Z725,Z725⟩,⟨(R Z1812 u97 97),(R (R Z6973 u24 24) u88 88),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u37 Z2710 37),Z3469⟩,⟨⟨(R u91 Z973 91),(R Z5545 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),(R Z7328 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2873,Z3757⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4406,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1385 91),Z5878,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z7654 u24 24) u88 88),Z2392,Z2392⟩,Z3174⟩,⟨⟨(R u91 Z558 91),Z5010,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,(R (R Z6484 u24 24) u88 88),Z1544,Z1544⟩,(R u98 Z2581 98),Z3296⟩,⟨⟨(R Z772 u80 80),Z5215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1880 37),Z7014,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2778 u38 38),Z3564⟩,⟨⟨Z1067,Z5625,Z1067,Z1067⟩,⟨Z2207,(R (R Z7398 u80 80) u85 85),Z2207,Z2207⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4546,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1423 91),(R (R Z6123 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R (R Z7677 u24 24) u88 88),Z2430,Z2430⟩,Z3203⟩,⟨⟨Z669,Z5039,Z669,Z669⟩,⟨(R u91 Z1580 91),(R Z6886 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2641,Z3313⟩,⟨⟨(R Z801 u8 8),Z5403,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1970 37),(R Z7078 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2808,Z3620⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z5733,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),(R (R (R Z7433 u24 24) u80 80) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2950 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4178,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1199 u88 88),(R Z5779 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2313 101),(R (R Z7509 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3052⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4682,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1504,(R Z6330 u80 80),Z1504,Z1504⟩,⟨Z2451,Z7808,Z2451,Z2451⟩,Z3262⟩,⟨⟨(R u10 Z690 10),Z5119,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6940 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2677,Z3412⟩,⟨⟨Z927,(R Z5466 u36 36),Z927,Z927⟩,⟨(R (R Z2036 u8 8) u36 36),Z7160,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2856,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,Z5849,Z1355,Z1355⟩,⟨Z2365,(R Z7601 u85 85),Z2365,Z2365⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z484 10),Z4953,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1529,(R (R Z6463 u24 24) u88 88),Z1529,Z1529⟩,(R u121 Z2519 121),Z3278⟩,⟨⟨Z729,(R Z5154 u36 36),Z729,Z729⟩,⟨(R Z1817 u97 97),(R (R Z6978 u24 24) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u101 Z2732 101),Z3475⟩,⟨⟨Z985,Z5569,Z985,Z985⟩,⟨(R Z2112 u97 97),(R (R Z7337 u24 24) u88 88),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2888,Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1390 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,(R (R Z7658 u24 24) u88 88),Z2403,Z2403⟩,Z3181⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z5014 u36 36),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1548,(R (R Z6489 u24 24) u88 88),Z1548,Z1548⟩,(R u98 Z2586 98),Z3300⟩,⟨⟨Z776,(R Z5276 u36 36),Z776,Z776⟩,⟨(R u101 Z1895 101),Z7025,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2784,Z3574⟩,⟨⟨Z1102,Z5656,Z1102,Z1102⟩,⟨(R Z2219 u108 108),(R (R (R (R Z7411 u24 24) u80 80) u85 85) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2933 121),Z3868⟩⟩,⟨⟨⟨Z247,(R Z4574 u36 36),Z247,Z247⟩,⟨(R u91 Z1427 91),Z6150,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R (R Z7681 u24 24) u88 88),Z2434,Z2434⟩,Z3208⟩,⟨⟨Z673,Z5066,Z673,Z673⟩,⟨(R u91 Z1590 91),Z6897,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2647,Z3317⟩,⟨⟨(R u65 Z866 65),Z5409,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1974 37),Z7084,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2824,Z3647⟩,⟨⟨(R Z1146 u85 85),Z5737,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7459 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2974 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4194,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5792,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z7558,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3074⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4714,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1508,(R (R Z6356 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2455,Z7813,Z2455,Z2455⟩,Z3266⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z6945 u80 80),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,Z2686,Z3418⟩,⟨⟨(R Z934 u66 66),Z5481,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z2054,Z7167,Z2054,Z2054⟩,Z2860,Z3746⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1377 27),Z5853,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,(R (R Z7635 u24 24) u88 88),Z2374,Z2374⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z541 91),Z4963,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1535,(R (R Z6474 u24 24) u88 88),Z1535,Z1535⟩,Z2541,Z3282⟩,⟨⟨Z747,Z5175,Z747,Z747⟩,⟨Z1850,Z6986,Z1850,Z1850⟩,(R Z2748 u85 85),Z3508⟩,⟨⟨(R u68 Z1018 68),Z5587,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7341 u24 24) u88 88),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2896,Z3824⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4502,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1394,Z6072,Z1394,Z1394⟩,⟨Z2411,(R (R Z7663 u24 24) u88 88),Z2411,Z2411⟩,Z3192⟩,⟨⟨Z640,Z5022,Z640,Z640⟩,⟨Z1553,Z6570,Z1553,Z1553⟩,Z2597,Z3305⟩,⟨⟨Z784,Z5296,Z784,Z784⟩,⟨(R u101 Z1902 101),Z7032,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2794,Z3595⟩,⟨⟨Z1112,Z5720,Z1112,Z1112⟩,⟨(R u44 Z2226 44),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2938 121),Z3879⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4598,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1447,Z6160,Z1447,Z1447⟩,⟨Z2438,(R (R Z7685 u24 24) u88 88),Z2438,Z2438⟩,Z3219⟩,⟨⟨(R u10 Z678 10),Z5085,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1597 91),(R Z6917 u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2652,Z3341⟩,⟨⟨Z901,Z5424,Z901,Z901⟩,⟨(R u101 Z1995 101),(R (R Z7110 u24 24) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2831,Z3663⟩,⟨⟨Z1164,Z5750,Z1164,Z1164⟩,⟨(R u37 Z2284 37),(R Z7479 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2978 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4214 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5819,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),(R (R (R Z7572 u24 24) u85 85) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u65 Z450 65),Z4730,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R (R Z6449 u24 24) u88 88),Z1513,Z1513⟩,⟨Z2475,Z7837,Z2475,Z2475⟩,Z3270⟩,⟨⟨(R Z721 u80 80),Z5141,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1786 u36 36),(R Z6967 u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2700,Z3446⟩,⟨⟨(R u27 Z954 27),Z5490,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2058 u102 102),(R Z7299 u80 80),(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z2865,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4374,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1381 91),Z5869,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),(R (R Z7640 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3155⟩,⟨⟨(R u91 Z550 91),Z4991,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,(R (R Z6480 u24 24) u88 88),Z1540,Z1540⟩,Z2574,Z3291⟩,⟨⟨Z765,Z5184,Z765,Z765⟩,⟨(R u98 (R u68 Z1857 68) 98),Z7006,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,Z2768,Z3524⟩,⟨⟨Z1044,Z5600,Z1044,Z1044⟩,⟨(R (R Z2166 u74 74) u108 108),Z7375,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R Z2907 u88 88),Z3837⟩⟩,⟨⟨⟨Z194,Z4526,Z194,Z194⟩,⟨(R u27 Z1400 27),(R Z6110 u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z7673 u24 24) u88 88),Z2418,Z2418⟩,Z3198⟩,⟨⟨Z647,Z5032,Z647,Z647⟩,⟨(R u27 Z1560 27),Z6622,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2626,Z3309⟩,⟨⟨Z793,(R Z5378 u36 36),Z793,Z793⟩,⟨(R u37 Z1960 37),Z7065,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2803 u102 102),Z3614⟩,⟨⟨Z1138,Z5728,Z1138,Z1138⟩,⟨(R u44 Z2233 44),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2943 121),Z3883⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4650,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1494 u85 85),Z6260,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2442 44),Z7728,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3240⟩,⟨⟨(R u10 Z682 10),Z5093,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1622,Z6926,Z1622,Z1622⟩,Z2660,Z3376⟩,⟨⟨Z908,Z5435,Z908,Z908⟩,⟨(R u101 Z1999 101),(R (R Z7115 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2839,Z3689⟩,⟨⟨(R Z1170 u24 24),(R Z5763 u36 36),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z2291 37),(R (R (R Z7489 u24 24) u85 85) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4162,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5771 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z7506 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u72 Z335 72),Z4666,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1501,(R Z6316 u80 80),Z1501,Z1501⟩,⟨(R u44 Z2448 44),Z7803,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3258⟩,⟨⟨Z687,Z5115,Z687,Z687⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6934 u24 24) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2674,Z3385⟩,⟨⟨Z920,Z5452,Z920,Z920⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7142,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2853,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z5832,Z1329,Z1329⟩,⟨Z2358,(R (R (R Z7577 u24 24) u85 85) u88 88),Z2358,Z2358⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z481 10),Z4917,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1518,(R (R Z6460 u24 24) u88 88),Z1518,Z1518⟩,(R (R Z2487 u80 80) u108 108),Z3275⟩,⟨⟨Z726,(R Z5150 u36 36),Z726,Z726⟩,⟨(R Z1813 u97 97),(R (R Z6974 u24 24) u88 88),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u37 Z2716 37),Z3470⟩,⟨⟨(R u91 Z977 91),(R Z5546 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2102 121),(R (R Z7332 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2876,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4414,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1387 91),(R Z6042 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2394,(R (R Z7655 u24 24) u88 88),Z2394,Z2394⟩,Z3176⟩,⟨⟨Z565,Z5011,Z565,Z565⟩,⟨Z1545,(R (R Z6485 u24 24) u88 88),Z1545,Z1545⟩,(R u98 Z2583 98),Z3297⟩,⟨⟨(R Z773 u80 80),Z5221,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1881 37),Z7022,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2779 u38 38),Z3566⟩,⟨⟨Z1095,Z5634,Z1095,Z1095⟩,⟨Z2209,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2209,Z2209⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4550,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1424 91),(R (R Z6124 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R (R Z7678 u24 24) u88 88),Z2431,Z2431⟩,Z3204⟩,⟨⟨Z670,Z5047,Z670,Z670⟩,⟨(R u91 Z1584 91),(R (R Z6889 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2642,Z3314⟩,⟨⟨(R Z803 u8 8),Z5404,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1971 37),(R Z7081 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2810,Z3642⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5734,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7438 u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2951 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4182,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5780 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7510 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4686,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1505,(R Z6332 u80 80),Z1505,Z1505⟩,⟨(R u44 Z2452 44),Z7809,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3263⟩,⟨⟨Z691,Z5120,Z691,Z691⟩,⟨(R u98 Z1752 98),(R Z6941 u80 80),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2678,Z3413⟩,⟨⟨(R Z930 u66 66),Z5473,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7163,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2857,Z3742⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4258,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1356 u74 74),Z5850,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2367,(R Z7604 u85 85),Z2367,Z2367⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z485 10),Z4957,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1530,(R (R Z6464 u24 24) u88 88),Z1530,Z1530⟩,(R u121 Z2523 121),Z3279⟩,⟨⟨Z732,Z5165,Z732,Z732⟩,⟨(R u98 Z1845 98),(R (R Z6979 u24 24) u88 88),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u101 Z2734 101),Z3489⟩,⟨⟨Z989,Z5570,Z989,Z989⟩,⟨Z2117,(R (R Z7338 u24 24) u88 88),Z2117,Z2117⟩,Z2890,Z3816⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4486,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u91 Z1391 91),(R (R Z6055 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,(R (R Z7659 u24 24) u88 88),Z2404,Z2404⟩,Z3186⟩,⟨⟨Z618,(R Z5017 u36 36),Z618,Z618⟩,⟨Z1549,(R (R Z6490 u24 24) u88 88),Z1549,Z1549⟩,(R u98 Z2587 98),Z3301⟩,⟨⟨Z778,Z5285,Z778,Z778⟩,⟨(R u101 Z1896 101),Z7028,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2786,Z3575⟩,⟨⟨Z1103,Z5661,Z1103,Z1103⟩,⟨(R Z2220 u108 108),(R (R Z7415 u80 80) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2934 121),Z3873⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4578 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1428 91),Z6152,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z7682 u24 24) u88 88),Z2435,Z2435⟩,Z3209⟩,⟨⟨Z674,(R Z5078 u36 36),Z674,Z674⟩,⟨(R u91 Z1591 91),Z6898,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2648,Z3326⟩,⟨⟨(R Z878 u85 85),Z5412,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1985 101),(R (R (R Z7095 u24 24) u85 85) u88 88),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2827,Z3649⟩,⟨⟨(R Z1147 u88 88),Z5747,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2276,(R Z7463 u80 80),Z2276,Z2276⟩,(R u121 Z2975 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5793,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,(R (R (R Z7567 u24 24) u85 85) u88 88),Z2325,Z2325⟩,(R Z3099 u108 108)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4718,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1509,(R (R (R Z6402 u24 24) u85 85) u88 88),Z1509,Z1509⟩,⟨Z2463,Z7833,Z2463,Z2463⟩,Z3267⟩,⟨⟨Z717,Z5131,Z717,Z717⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6947 u24 24) u88 88),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2688,Z3420⟩,⟨⟨(R Z935 u66 66),Z5485,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u72 Z2055 72),Z7168,(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2861,Z3747⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4346,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1378 91),Z5854,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2376 u102 102),(R (R Z7637 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z544 91),Z4980,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1537,(R (R Z6475 u24 24) u88 88),Z1537,Z1537⟩,Z2554,Z3283⟩,⟨⟨Z750,Z5177,Z750,Z750⟩,⟨(R u68 Z1851 68),Z7001,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2753,Z3517⟩,⟨⟨(R u68 Z1029 68),Z5591,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R (R Z7342 u24 24) u88 88),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,Z2897,Z3825⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4506,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u27 Z1395 27),Z6084,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,(R (R Z7664 u24 24) u88 88),Z2414,Z2414⟩,Z3194⟩,⟨⟨Z642,Z5025,Z642,Z642⟩,⟨(R u27 Z1554 27),Z6572,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2600,Z3306⟩,⟨⟨Z787,Z5365,Z787,Z787⟩,⟨(R u101 Z1903 101),Z7034,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2797,Z3599⟩,⟨⟨Z1113,Z5721,Z1113,Z1113⟩,⟨(R u44 Z2227 44),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2939 121),Z3880⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4622,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1455,Z6166,Z1455,Z1455⟩,⟨Z2439,(R (R Z7686 u24 24) u88 88),Z2439,Z2439⟩,Z3233⟩,⟨⟨Z679,Z5089,Z679,Z679⟩,⟨(R u91 Z1598 91),(R (R Z6920 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2654,Z3372⟩,⟨⟨Z904,Z5431,Z904,Z904⟩,⟨(R u101 Z1996 101),(R (R Z7112 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2834,Z3666⟩,⟨⟨Z1167,Z5751,Z1167,Z1167⟩,⟨(R u37 Z2285 37),(R Z7480 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2979 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z5820,Z1307,Z1307⟩,⟨(R Z2351 u38 38),(R (R (R Z7573 u24 24) u85 85) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z455 u74 74),Z4906,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1514,(R (R Z6450 u24 24) u88 88),Z1514,Z1514⟩,⟨(R Z2482 u108 108),Z7839,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3271⟩,⟨⟨(R Z722 u74 74),Z5144,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1787 u36 36),(R Z6968 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u37 Z2703 37),Z3449⟩,⟨⟨(R u91 Z964 91),Z5491,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u57 Z2076 57),(R Z7301 u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2867,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4378,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1382 91),Z5870,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7641 u24 24) u88 88),Z2382,Z2382⟩,Z3158⟩,⟨⟨(R u91 Z554 91),Z5004,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,(R (R Z6481 u24 24) u88 88),Z1541,Z1541⟩,(R u98 Z2577 98),Z3292⟩,⟨⟨Z768,Z5187,Z768,Z768⟩,⟨(R u98 (R u68 Z1860 68) 98),Z7007,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,(R Z2774 u38 38),Z3525⟩,⟨⟨Z1063,Z5601,Z1063,Z1063⟩,⟨Z2170,Z7384,Z2170,Z2170⟩,(R Z2908 u88 88),Z3840⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4530,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1401 27),(R Z6112 u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R (R Z7674 u24 24) u88 88),Z2424,Z2424⟩,Z3199⟩,⟨⟨Z665,Z5033,Z665,Z665⟩,⟨(R u27 Z1565 27),Z6624,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2630,Z3310⟩,⟨⟨Z796,(R Z5379 u36 36),Z796,Z796⟩,⟨(R u37 Z1961 37),(R Z7068 u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2804 u102 102),Z3615⟩,⟨⟨Z1139,Z5729,Z1139,Z1139⟩,⟨(R u44 Z2235 44),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2944 121),Z3891⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4657,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1495 u85 85),(R (R (R Z6301 u24 24) u80 80) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2443,Z7773,Z2443,Z2443⟩,Z3245⟩,⟨⟨(R u10 Z683 10),Z5094,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1628 u24 24),Z6927,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2662,Z3378⟩,⟨⟨Z913,Z5436,Z913,Z913⟩,⟨(R u101 Z2000 101),(R (R Z7116 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2840,Z3690⟩,⟨⟨(R Z1173 u24 24),(R Z5765 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2294 37),(R Z7490 u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5775 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),(R (R Z7507 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z352,Z4670,Z352,Z352⟩,⟨Z1502,(R Z6318 u80 80),Z1502,Z1502⟩,⟨Z2449,Z7806,Z2449,Z2449⟩,Z3259⟩,⟨⟨(R u10 Z688 10),Z5116,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6935 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2675,Z3386⟩,⟨⟨Z922,Z5457,Z922,Z922⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7143,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2854,Z3727⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4242,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1344,Z5847,Z1344,Z1344⟩,⟨Z2359,(R Z7584 u85 85),Z2359,Z2359⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z482 10),Z4945,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1521,(R (R Z6461 u24 24) u88 88),Z1521,Z1521⟩,(R u57 Z2497 57),Z3276⟩,⟨⟨Z727,(R Z5152 u36 36),Z727,Z727⟩,⟨(R Z1814 u97 97),(R (R Z6976 u24 24) u88 88),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u37 Z2720 37),Z3471⟩,⟨⟨(R u91 Z979 91),(R Z5548 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2106 121),(R (R Z7334 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2886,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4418,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1388 91),(R Z6044 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2395,(R (R Z7656 u24 24) u88 88),Z2395,Z2395⟩,Z3178⟩,⟨⟨(R u10 Z577 10),(R Z5012 u36 36),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1546,(R (R Z6486 u24 24) u88 88),Z1546,Z1546⟩,(R u98 Z2584 98),Z3298⟩,⟨⟨(R Z774 u80 80),(R Z5237 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1885 37),Z7023,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2780,Z3570⟩,⟨⟨Z1100,Z5647,Z1100,Z1100⟩,⟨Z2214,(R Z7403 u80 80),Z2214,Z2214⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4562 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1425 91),Z6134,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,(R (R Z7679 u24 24) u88 88),Z2432,Z2432⟩,Z3206⟩,⟨⟨Z671,Z5051,Z671,Z671⟩,⟨(R u91 Z1585 91),Z6895,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2644,Z3315⟩,⟨⟨(R u1 Z836 1),Z5405,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1972 37),(R Z7082 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2811,Z3644⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5735,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2246 44),(R Z7439 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 Z2953 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5783 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7511 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4690,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1506,(R Z6351 u85 85),Z1506,Z1506⟩,⟨(R u44 Z2453 44),Z7810,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3264⟩,⟨⟨Z705,Z5123,Z705,Z705⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6942 u80 80),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2680,Z3415⟩,⟨⟨(R Z932 u66 66),Z5474,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u72 Z2046 72),Z7164,(R u72 Z2046 72),(R u72 Z2046 72)⟩,Z2858,Z3743⟩⟩,⟨⟨⟨Z88,Z4286,Z88,Z88⟩,⟨(R Z1357 u74 74),Z5851,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2368,(R Z7607 u85 85),Z2368,Z2368⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z524 27),Z4958,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1532,(R (R Z6470 u24 24) u88 88),Z1532,Z1532⟩,(R u121 Z2525 121),Z3280⟩,⟨⟨Z733,Z5171,Z733,Z733⟩,⟨(R u98 Z1847 98),(R (R Z6980 u24 24) u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u101 Z2738 101),Z3491⟩,⟨⟨Z1004,Z5571,Z1004,Z1004⟩,⟨(R u44 Z2118 44),(R (R Z7339 u24 24) u88 88),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2891,Z3817⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z4490,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u91 Z1392 91),(R (R Z6056 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R (R Z7661 u24 24) u88 88),Z2406,Z2406⟩,Z3187⟩,⟨⟨Z621,(R Z5018 u36 36),Z621,Z621⟩,⟨Z1550,(R (R Z6491 u24 24) u88 88),Z1550,Z1550⟩,Z2589,Z3303⟩,⟨⟨Z780,Z5294,Z780,Z780⟩,⟨(R u101 Z1897 101),Z7029,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2790,Z3579⟩,⟨⟨Z1104,Z5717,Z1104,Z1104⟩,⟨(R Z2221 u108 108),(R (R Z7420 u80 80) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2936 121),Z3874⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4582 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1429 91),Z6154,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2436 44),(R (R Z7683 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3210⟩,⟨⟨Z675,Z5082,Z675,Z675⟩,⟨(R u91 Z1592 91),Z6899,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2649,Z3327⟩,⟨⟨Z883,(R Z5421 u36 36),Z883,Z883⟩,⟨(R u101 Z1986 101),(R (R Z7107 u24 24) u88 88),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2829,Z3651⟩,⟨⟨Z1148,Z5748,Z1148,Z1148⟩,⟨(R u37 Z2278 37),(R Z7465 u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2976 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5799,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R (R (R Z7569 u24 24) u85 85) u88 88),Z2329,Z2329⟩,Z3100⟩,⟨⟨(R u65 Z443 65),Z4722,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1511,(R (R (R Z6404 u24 24) u85 85) u88 88),Z1511,Z1511⟩,⟨Z2464,Z7835,Z2464,Z2464⟩,Z3268⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5136,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R (R Z6959 u24 24) u85 85) u88 88),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2691,Z3441⟩,⟨⟨(R u27 Z941 27),Z5487,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u72 Z2056 72),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2862,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4358,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1379 91),Z5857,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),(R (R Z7638 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z546 91),(R Z4981 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1538,(R (R Z6476 u24 24) u88 88),Z1538,Z1538⟩,(R u98 Z2570 98),Z3284⟩,⟨⟨Z761,Z5178,Z761,Z761⟩,⟨(R u68 Z1854 68),Z7004,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2755,Z3519⟩,⟨⟨(R u68 Z1031 68),Z5596,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u98 Z2148 98),Z7347,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2899,Z3833⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4514 u36 36),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u27 Z1398 27),Z6093,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R Z7665 u24 24) u88 88),Z2415,Z2415⟩,Z3196⟩,⟨⟨Z643,Z5026,Z643,Z643⟩,⟨(R u27 Z1558 27),Z6580,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2604,Z3307⟩,⟨⟨Z789,(R Z5376 u36 36),Z789,Z789⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z7056 u24 24) u88 88),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R Z2800 u102 102),Z3604⟩,⟨⟨Z1114,Z5725,Z1114,Z1114⟩,⟨(R u44 Z2229 44),(R (R (R Z7426 u24 24) u80 80) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2940 121),Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4638,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1470,(R (R Z6246 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u44 Z2440 44),(R (R Z7687 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3234⟩,⟨⟨Z680,Z5090,Z680,Z680⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,Z2656,Z3373⟩,⟨⟨Z906,Z5432,Z906,Z906⟩,⟨(R u101 Z1997 101),(R (R Z7113 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2836,Z3668⟩,⟨⟨Z1168,Z5752,Z1168,Z1168⟩,⟨(R u37 Z2287 37),(R Z7482 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2980 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4222,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u10 Z1319 10),Z5821,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2353 u38 38),(R (R (R Z7574 u24 24) u85 85) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3105⟩,⟨⟨(R u10 Z471 10),Z4910,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1515,(R (R Z6451 u24 24) u88 88),Z1515,Z1515⟩,⟨(R (R Z2483 u80 80) u108 108),Z7843,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3272⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5145,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1788 u36 36),(R Z6969 u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u37 Z2706 37),Z3463⟩,⟨⟨(R u91 Z970 91),Z5493,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2093 121),(R (R Z7308 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2870,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4394,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1383 91),Z5871,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R (R Z7642 u24 24) u88 88),Z2388,Z2388⟩,Z3172⟩,⟨⟨(R u91 Z555 91),Z5005,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,(R (R Z6482 u24 24) u88 88),Z1542,Z1542⟩,(R u98 Z2579 98),Z3293⟩,⟨⟨Z770,Z5191,Z770,Z770⟩,⟨(R u68 Z1863 68),Z7010,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2776 u38 38),Z3539⟩,⟨⟨Z1065,Z5606,Z1065,Z1065⟩,⟨(R u44 Z2175 44),Z7389,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z2910 u88 88),Z3841⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4538,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1421 91),(R (R Z6121 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R (R Z7675 u24 24) u88 88),Z2427,Z2427⟩,Z3200⟩,⟨⟨Z666,Z5034,Z666,Z666⟩,⟨(R u27 Z1571 27),Z6680,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2632,Z3311⟩,⟨⟨(R Z798 u8 8),Z5392,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 Z1962 37),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2805 u102 102),Z3616⟩,⟨⟨Z1140,Z5730,Z1140,Z1140⟩,⟨(R u44 Z2236 44),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2945 121),Z4050⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4658,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1498 u85 85),(R (R (R Z6302 u24 24) u80 80) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2444,Z7774,Z2444,Z2444⟩,Z3247⟩,⟨⟨(R u10 Z684 10),Z5095,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1629,Z6930,Z1629,Z1629⟩,Z2665,Z3380⟩,⟨⟨Z914,Z5441,Z914,Z914⟩,⟨Z2009,(R (R Z7117 u24 24) u88 88),Z2009,Z2009⟩,Z2841,Z3691⟩,⟨⟨Z1193,(R Z5766 u36 36),Z1193,Z1193⟩,⟨(R u37 Z2296 37),(R (R Z7501 u24 24) u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4174,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5776 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),(R (R Z7508 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4678,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1503,(R Z6320 u80 80),Z1503,Z1503⟩,⟨Z2450,Z7807,Z2450,Z2450⟩,Z3260⟩,⟨⟨(R u10 Z689 10),(R Z5117 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6938 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2676,Z3390⟩,⟨⟨Z924,Z5462,Z924,Z924⟩,⟨(R (R Z2035 u8 8) u38 38),Z7159,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2855,Z3729⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4246,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1354 u74 74),Z5848,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2362,(R Z7597 u85 85),Z2362,Z2362⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z483 10),Z4948,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1526,(R (R Z6462 u24 24) u88 88),Z1526,Z1526⟩,(R u121 Z2516 121),Z3277⟩,⟨⟨Z728,(R Z5153 u36 36),Z728,Z728⟩,⟨(R Z1815 u97 97),(R (R Z6977 u24 24) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u101 Z2729 101),Z3472⟩,⟨⟨(R u91 Z980 91),Z5568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2109 121),(R (R Z7335 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2887,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4442,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1389 91),(R Z6052 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z7657 u24 24) u88 88),Z2401,Z2401⟩,Z3180⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5013 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1547,(R (R Z6488 u24 24) u88 88),Z1547,Z1547⟩,Z2585,Z3299⟩,⟨⟨(R Z775 u80 80),(R Z5269 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7024,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2781,Z3572⟩,⟨⟨Z1101,Z5655,Z1101,Z1101⟩,⟨(R Z2217 u108 108),(R Z7408 u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2932 121),Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4566 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1426 91),Z6136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R (R Z7680 u24 24) u88 88),Z2433,Z2433⟩,Z3207⟩,⟨⟨(R u10 Z672 10),(R Z5063 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1586 91),Z6896,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2645,Z3316⟩,⟨⟨(R u65 Z859 65),Z5408,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1973 37),(R (R Z7083 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2815,Z3645⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5736,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7453 u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2973 121),(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4190,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5789,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),Z7513,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u44 Z3072 44)⟩,⟨⟨Z406,Z4710,Z406,Z406⟩,⟨Z1507,(R (R Z6354 u24 24) u88 88),Z1507,Z1507⟩,⟨(R u44 Z2454 44),Z7811,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3265⟩,⟨⟨Z706,Z5125,Z706,Z706⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z6943 u80 80),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,Z2684,Z3417⟩,⟨⟨(R Z933 u66 66),Z5478,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u72 Z2047 72),Z7165,(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z2859,Z3745⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4290,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1358 u74 74),Z5852,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2371,(R (R Z7634 u24 24) u88 88),Z2371,Z2371⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z531 27),Z4959,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1534,(R (R Z6473 u24 24) u88 88),Z1534,Z1534⟩,(R u121 Z2529 121),Z3281⟩,⟨⟨Z739,Z5174,Z739,Z739⟩,⟨(R u98 (R u68 Z1848 68) 98),(R (R Z6981 u24 24) u88 88),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,(R u101 Z2740 101),Z3495⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z5577,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u44 Z2129 44),(R (R Z7340 u24 24) u88 88),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2893,Z3823⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4498,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u91 Z1393 91),Z6068,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,(R (R Z7662 u24 24) u88 88),Z2407,Z2407⟩,Z3188⟩,⟨⟨Z639,Z5021,Z639,Z639⟩,⟨Z1551,(R (R Z6492 u24 24) u88 88),Z1551,Z1551⟩,Z2594,Z3304⟩,⟨⟨Z783,Z5295,Z783,Z783⟩,⟨(R u101 Z1901 101),Z7030,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2792,Z3591⟩,⟨⟨Z1105,Z5718,Z1105,Z1105⟩,⟨(R u44 Z2224 44),(R (R Z7422 u80 80) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2937 121),Z3875⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4594,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1430 91),Z6156,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R (R Z7684 u24 24) u88 88),Z2437,Z2437⟩,Z3211⟩,⟨⟨(R u10 Z676 10),Z5083,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1596 91),Z6900,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2651,Z3339⟩,⟨⟨Z894,Z5423,Z894,Z894⟩,⟨(R u101 Z1987 101),(R (R Z7109 u24 24) u88 88),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2830,Z3661⟩,⟨⟨Z1160,Z5749,Z1160,Z1160⟩,⟨(R u37 Z2281 37),(R Z7474 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2977 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5811,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2339,(R (R (R Z7570 u24 24) u85 85) u88 88),Z2339,Z2339⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z447 65),Z4726,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R Z6420 u85 85),Z1512,Z1512⟩,⟨Z2469,Z7836,Z2469,Z2469⟩,Z3269⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5140,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1765,(R Z6962 u85 85),Z1765,Z1765⟩,Z2699,Z3443⟩,⟨⟨(R u27 Z947 27),Z5489,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u72 Z2057 72),(R Z7296 u80 80),(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2864,Z3750⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1380 91),Z5863,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),(R (R Z7639 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z548 91),Z4983,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R (R Z6478 u24 24) u88 88),Z1539,Z1539⟩,(R u98 Z2573 98),Z3288⟩,⟨⟨Z764,Z5180,Z764,Z764⟩,⟨(R u98 Z1856 98),Z7005,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2762,Z3521⟩,⟨⟨(R Z1037 u88 88),(R Z5598 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z2160 98),Z7369,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2902,Z3835⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4522,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u27 Z1399 27),Z6095,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,(R (R Z7666 u24 24) u88 88),Z2416,Z2416⟩,Z3197⟩,⟨⟨Z645,Z5029,Z645,Z645⟩,⟨(R u27 Z1559 27),Z6620,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2623,Z3308⟩,⟨⟨Z790,(R Z5377 u36 36),Z790,Z790⟩,⟨(R u37 Z1959 37),Z7064,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2802 u102 102),Z3613⟩,⟨⟨Z1115,Z5727,Z1115,Z1115⟩,⟨(R u44 Z2230 44),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2942 121),Z3882⟩⟩,⟨⟨⟨Z300,Z4642,Z300,Z300⟩,⟨Z1483,(R (R Z6248 u24 24) u88 88),Z1483,Z1483⟩,⟨(R u44 Z2441 44),Z7701,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3239⟩,⟨⟨Z681,Z5091,Z681,Z681⟩,⟨Z1618,Z6924,Z1618,Z1618⟩,Z2658,Z3375⟩,⟨⟨Z907,(R Z5433 u36 36),Z907,Z907⟩,⟨(R u101 Z1998 101),(R (R Z7114 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2837,Z3670⟩,⟨⟨(R Z1169 u24 24),(R Z5761 u36 36),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u37 Z2290 37),(R Z7487 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2981 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4226,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u10 Z1321 10),Z5828,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2355 u38 38),(R (R (R Z7575 u24 24) u85 85) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z475 10),(R Z4911 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1516,(R (R Z6452 u24 24) u88 88),Z1516,Z1516⟩,⟨(R Z2485 u80 80),Z7846,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3273⟩,⟨⟨Z724,Z5146,Z724,Z724⟩,⟨Z1811,(R (R Z6971 u24 24) u88 88),Z1811,Z1811⟩,(R u37 Z2708 37),Z3465⟩,⟨⟨(R u91 Z971 91),(R Z5544 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z7320 u24 24) u85 85) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2871,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4398,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1384 91),Z5872,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R (R Z7652 u24 24) u88 88),Z2389,Z2389⟩,Z3173⟩,⟨⟨(R u91 Z557 91),Z5008,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R (R Z6483 u24 24) u88 88),Z1543,Z1543⟩,Z2580,Z3294⟩,⟨⟨(R Z771 u80 80),Z5214,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1879 37),Z7011,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2777 u38 38),Z3563⟩,⟨⟨Z1066,(R Z5609 u36 36),Z1066,Z1066⟩,⟨(R u44 Z2179 44),Z7390,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R Z2911 u88 88),Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4542,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1422 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R (R Z7676 u24 24) u88 88),Z2429,Z2429⟩,Z3201⟩,⟨⟨Z668,Z5036,Z668,Z668⟩,⟨(R u27 Z1572 27),Z6885,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2639,Z3312⟩,⟨⟨(R Z799 u8 8),Z5394,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1969 37),(R Z7071 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2806,Z3619⟩,⟨⟨Z1141,Z5731,Z1141,Z1141⟩,⟨(R u44 Z2239 44),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2947 57),Z4054⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4659,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1499 u85 85),(R (R (R Z6303 u24 24) u80 80) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2446 44),Z7789,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3251⟩,⟨⟨Z685,Z5099,Z685,Z685⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6932 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2668 u36 36),Z3382⟩,⟨⟨Z916,Z5443,Z916,Z916⟩,⟨Z2011,Z7124,Z2011,Z2011⟩,Z2847,Z3692⟩,⟨⟨Z1194,(R Z5767 u36 36),Z1194,Z1194⟩,⟨Z2299,(R (R Z7503 u24 24) u88 88),Z2299,Z2299⟩,(R u57 (R u27 Z3015 27) 57),Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24193 ok24193)
