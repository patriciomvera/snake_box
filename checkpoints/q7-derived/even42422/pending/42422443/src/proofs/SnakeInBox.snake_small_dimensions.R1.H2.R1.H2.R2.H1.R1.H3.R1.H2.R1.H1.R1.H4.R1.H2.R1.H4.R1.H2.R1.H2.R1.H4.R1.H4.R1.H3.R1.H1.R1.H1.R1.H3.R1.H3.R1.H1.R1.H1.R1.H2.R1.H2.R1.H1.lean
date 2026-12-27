import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8707754992490189996044) (lf 57349)) (node (lf 128104984289447) (lf 1144021520621748288) (lf 1044956066809086032) (lf 128104984289447)) (node (lf 1794253) (lf 8412724190796216795166) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 1153019920293822476) (lf 16040943843) (lf 16040943843))) (node (node (lf 95117487743109) (lf 3195229) (lf 13288128580) (lf 95117487743109)) (node (lf 132503030849705) (lf 1026907586123563038) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553853078) (lf 1080990365681238056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 135804450734140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 107214867136570) (lf 8560280126788628873242) (lf 120409073885339)) (node (lf 8120639513) (lf 8486213926217247342616) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 1080969475765305396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 96766150443016) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631633) (lf 963877533915988008) (lf 8707854091473201627184) (lf 88521357631633)) (node (lf 17114325151) (lf 9297933718055750565916) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611234) (lf 1080989269122383956) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680481138641207360) (lf 8560289124092278980616) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8781650055176219508748) (lf 1597587)) (node (lf 15772115119) (lf 1135023667417153620) (lf 9445732885811436437596) (lf 15772115119)) (node (lf 7449747535) (lf 6862963506918730334248) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091565) (lf 974928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773257) (lf 3539303) (lf 15570108496) (lf 97317584773257)) (node (lf 8855234388183685070992) (lf 954857688666898476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967087323) (lf 9297996777246626889772) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 127555362160708) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 878304192119652376) (lf 990879885126303776) (lf 51131384602653)) (node (lf 11585104751533025091634) (lf 8486313005409049673752) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051153) (lf 1008916280176803898) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419772) (lf 8117261021547782684680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863905425) (lf 963877534184423468) (lf 1071965570347876412) (lf 123705863905425)) (node (lf 106115691323553) (lf 1008916278163537948) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 9150621013826612281444) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224555201) (lf 120955675049996) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 319495) (lf 3309885) (lf 129752707727386) (lf 319495)) (node (lf 59927477723149) (lf 1035953271707844708) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 9371756729744811786280) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 84670381785114) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 3424627) (lf 140753461313646) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 131954281414720) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718556701) (lf 9298167914032467279916) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 122057803939920) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846491) (lf 878307490923020316) (lf 8191345248612301635616) (lf 2214846491)) (node (lf 35738221977645) (lf 9150539907251877609496) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 1008916280579457088) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 8117360100739585015816) (lf 2089087) (lf 2089087))) (node (node (lf 6778363945) (lf 1116999921649516590) (lf 999920069864292420) (lf 6778363945)) (node (lf 680003) (lf 9372062967922403770396) (lf 680003) (lf 680003)) (node (lf 128108608659657) (lf 135798813491208) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 8117288045344570212364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111941) (lf 3260743) (lf 11811815472) (lf 110512261111941)) (node (lf 131403519221927) (lf 774702708455473176) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283858) (lf 1035937876733116456) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192107241) (lf 891809487940640816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 3359103) (lf 1071941381091983386) (lf 88520954929289)) (node (lf 1564839) (lf 138554572406908) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 963880283097710638) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 76974940848136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581619609754) (lf 1026927928028200990) (lf 891809487940780080) (lf 999903581619609754)) (node (lf 8523358271) (lf 9297870667660967264284) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 1008923977697722454) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 891787498379329544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515811) (lf 954870335869190202) (lf 1044943972181082182) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 8412526032412612132894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 98415686483980) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293455) (lf 990868890009960460) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3457321) (lf 999876089399083020) (lf 286727)) (node (lf 128104984289417) (lf 125357748936804) (lf 1044957166320730192) (lf 128104984289417)) (node (lf 1925327) (lf 9298167906335885885470) (lf 1925327) (lf 1925327)) (node (lf 2056427) (lf 16577200160) (lf 2056427) (lf 2056427))) (node (node (lf 918820095555379332) (lf 3162463) (lf 15570108484) (lf 918820095555379332)) (node (lf 106114751766697) (lf 783718703803252776) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 9298275998224501112872) (lf 5839167513) (lf 5839167513)) (node (lf 2007251) (lf 135805658841148) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952629915) (lf 117660831580246) (lf 792721500716531744) (lf 981886983952629915)) (node (lf 12416622745) (lf 8264898033328603856920) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 1080980470881746996) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 9127460872) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 131952670171176) (lf 8781650074967428808752) (lf 106113677910169)) (node (lf 35738222010417) (lf 8264952078723155656732) (lf 35738222010417) (lf 35738222010417)) (node (lf 134156258181349) (lf 9298276022413756923988) (lf 134156258181349) (lf 134156258181349)) (node (lf 141304359002305) (lf 8707908112678497615880) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3408183) (lf 9445777877827245113356) (lf 872488965)) (node (lf 128655344107682) (lf 1035945575126450262) (lf 9445804943405474496604) (lf 128655344107682)) (node (lf 647239) (lf 1080958479843557416) (lf 647239) (lf 647239)) (node (lf 9298240007368016167116) (lf 14899634270) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96767761850508) (lf 3244397) (lf 122060555403356) (lf 96767761850508)) (node (lf 1466419) (lf 1116987275252531244) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 9150449846254446313516) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 135805658841156) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038606860) (lf 963877532842246168) (lf 1071944679626932256) (lf 10478164998020038606860)) (node (lf 16845856923) (lf 8264979098121896673304) (lf 16845856923) (lf 16845856923)) (node (lf 8657838175) (lf 8486511182484352008250) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768221) (lf 9445426594857286320136) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8265006124671624773784) (lf 131952938606636) (lf 990900775847247940) (lf 8265006124671624773784)) (node (lf 141300197695665) (lf 9298122869240100470812) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 9298276032309361573990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303419248833) (lf 130851279847436) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 10737975328) (lf 11208302727)) (node (lf 130304007577741) (lf 1144039662764933220) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 9150422822457658785832) (lf 6107586579) (lf 6107586579)) (node (lf 140203907735783) (lf 990890334647713818) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 3408249) (lf 8117288053041151606810) (lf 10671562903)) (node (lf 16376045746) (lf 125357748519012) (lf 16376045746) (lf 16376045746)) (node (lf 12839492372788973043740) (lf 9298185928430976794668) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298276040562678857908) (lf 999920075568562268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375612447) (lf 1008913529384468508) (lf 9445723845626832846880) (lf 6375612447)) (node (lf 68723839311917) (lf 8486511163792654336024) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 9150593972437638709312) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457101795695841518534718) (lf 74771354583048) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348927599370633250) (lf 109964250480692) (lf 1153042459476590660) (lf 10773348927599370633250)) (node (lf 1459221260487139394) (lf 9150341752166807830558) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404841) (lf 1112518859460280328) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227913) (lf 8781370831999322030092) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 129754184122416) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 711654512695427100) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16376365269) (lf 7896161319033439420456) (lf 16376365269) (lf 16376365269)) (node (lf 132507192074417) (lf 990890336124108848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101165338640520) (lf 3473791) (lf 999883785980379162) (lf 101165338640520)) (node (lf 2023591) (lf 6198808653873847435288) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 8486529190285791756334) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445854497302812360888) (lf 630578718649188360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022470681) (lf 1116999920575774750) (lf 1044931877553078320) (lf 18144022470681)) (node (lf 4228243487) (lf 8264898035527627112476) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520133) (lf 1117015866312949856) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841345) (lf 8781541966586139164680) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1384489) (lf 1116999922454822970) (lf 8191345269503022563398) (lf 1384489)) (node (lf 15570903238) (lf 9297969747952281223198) (lf 15570903238) (lf 15570903238)) (node (lf 9150634525732254580904) (lf 891789700019830796) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490073) (lf 891789696731480076) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1152998479011381260) (lf 1106053)) (node (lf 1044931881915957384) (lf 138551888470140) (lf 1071984262045827152) (lf 1044931881915957384)) (node (lf 1053962173398220994) (lf 9298185920734395400222) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399517284) (lf 1466428) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 148437157003270) (lf 3514795) (lf 13288210502) (lf 148437157003270)) (node (lf 132504104607917) (lf 109962438246440) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 7084360466799689891884) (lf 8120967253) (lf 8120967253)) (node (lf 2023603) (lf 135802974158916) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 16107307075) (lf 8707655924293503942688) (lf 18143888236557)) (node (lf 16711688377) (lf 8412490000317058220056) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 9298185932829023305780) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889607261) (lf 129751499767816) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454623) (lf 1134999473396146216) (lf 120952453627964) (lf 123708011454623)) (node (lf 70922862567457) (lf 9150395794262824747036) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273252903) (lf 9150621011627589025888) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358904033) (lf 9445804897225986129928) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 87971265249306) (lf 4630618117)) (node (lf 3288702989) (lf 1144031966183538774) (lf 8781713150650979549278) (lf 3288702989)) (node (lf 14966972615) (lf 6862999535715749363752) (lf 14966972615) (lf 14966972615)) (node (lf 9298226494919463764140) (lf 15838576691) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570256915) (lf 3162479) (lf 140752253354076) (lf 5570256915)) (node (lf 417811) (lf 864790094165835828) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 1026930677746794540) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 135802974240838) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230797) (lf 131954482806808) (lf 8707755003485306273824) (lf 121506572230797)) (node (lf 35738222026781) (lf 9297996766251510611992) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329633) (lf 1080989267377553466) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653533) (lf 8191075019440519381000) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1335331) (lf 1144021519279570988) (lf 1071965570347876420) (lf 1335331)) (node (lf 1153027620231119024) (lf 8486529180390187106332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 806232303356608520) (lf 1908841) (lf 1908841)) (node (lf 9482770506746634698944) (lf 693631312992616460) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1122313) (lf 3195205) (lf 122056528871456) (lf 1122313)) (node (lf 4228259887) (lf 1144040762276560998) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 8265006128515753967656) (lf 14430134419) (lf 14430134419)) (node (lf 132507191861423) (lf 98417028661280) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429642899) (lf 3539321) (lf 792718202181648410) (lf 14429642899)) (node (lf 1515699) (lf 1026937272937513044) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 1144046258291195948) (lf 139103053766813) (lf 139103053766813)) (node (lf 974935) (lf 1153042462899437660) (lf 974935) (lf 974935))) (node (node (lf 86441664369572614550798358) (lf 1116999920441557020) (lf 9445732852826087604256) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 9150620972045170425880) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 9298185939426093072448) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358887615) (lf 1071931485487333384) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 1026927929504596020) (lf 1153043558988234820) (lf 1368103)) (node (lf 1630279) (lf 8412490003615593103390) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 12013633548) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 792710505600253964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793297612932) (lf 3178833) (lf 13288128572) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 109961632940060) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 8265105207707556298792) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347121) (lf 1071955129416925232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673631771) (lf 107212585435160) (lf 891797393983979546) (lf 32437673631771)) (node (lf 4362543157) (lf 8486204919017992585240) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 7084387492795500675124) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 8117197971152999383048) (lf 2056315) (lf 2056315))) (node (node (lf 35736342732825) (lf 878297596123529256) (lf 8117459201921619902512) (lf 35736342732825)) (node (lf 12953575599) (lf 9150341751067296202780) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1117018065336205412) (lf 7315726437) (lf 7315726437)) (node (lf 70926889590881) (lf 1044909887320621064) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3288670217) (lf 954870336271843392) (lf 8560289158177139441734) (lf 3288670217)) (node (lf 127556839325832) (lf 9150422816960100646942) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 999897532962947084) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 1044912086343778316) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 8781641047976964751372) (lf 1204359)) (node (lf 11745468579) (lf 1026937276360065108) (lf 1153052355081388112) (lf 11745468579)) (node (lf 129757137707148) (lf 1144046257351671838) (lf 129757137707148) (lf 129757137707148)) (node (lf 1639378441399468076) (lf 13288128563) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1216014783430770694) (lf 3408231) (lf 130855172161606) (lf 1216014783430770694)) (node (lf 132503030800529) (lf 1134999474738790440) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 9297969755648862617644) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 16576544836) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 139651064135806) (lf 990879885126238240) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 6862999526919656341528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 8265006138411358617658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889361469) (lf 693629113432489992) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677893777) (lf 878304193461829676) (lf 130849266237500) (lf 106113677893777)) (node (lf 96716463925156082222497824) (lf 1080966175619760156) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407277777123) (lf 9298276029010826690656) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 9395732492) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3391803) (lf 10335420442) (lf 1105927)) (node (lf 59926672416781) (lf 131956429316192) (lf 9445795942803289505896) (lf 59926672416781)) (node (lf 184724396580942) (lf 8486313014205142695976) (lf 184724396580942) (lf 184724396580942)) (node (lf 61030076833839) (lf 15973376110) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 945853788618670227) (lf 3342703) (lf 140752387571806) (lf 945853788618670227)) (node (lf 1466515) (lf 109963646206010) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 9150539918246993887276) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114389) (lf 1044943977214443590) (lf 16712114389) (lf 16712114389))) (node (node (lf 990879889489084556) (lf 878288799225069596) (lf 999887084515360800) (lf 990879889489084556)) (node (lf 68723570860085) (lf 131954818351128) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 1135039059975962682) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 9445453616455050592264) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3557138467) (lf 1008913530592428078) (lf 127550328799300) (lf 3557138467)) (node (lf 1153027619828400288) (lf 9150620974244193681436) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500738601) (lf 98415418048520) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195139) (lf 6493974566855176880140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92919001325703) (lf 3342661) (lf 140748226822176) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 1135043458626453624) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5704933445) (lf 954873083440300072) (lf 5704933445) (lf 5704933445)) (node (lf 8855513644349823500462) (lf 1071955128343183392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 3391869) (lf 84666959233050) (lf 1253401)) (node (lf 2023609) (lf 1144037460319125600) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 8486313017503677579310) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 1071984266676387944) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326807) (lf 878307491057238046) (lf 9445795903220870905888) (lf 122606352326807)) (node (lf 95509714830349899516968988) (lf 8264852999531353325596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1859683) (lf 1026937276695609428) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106334) (lf 999873890375729160) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 1071986461069115460) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 1080959578684112926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 806232303625043980) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162383) (lf 8707655913298387664908) (lf 3162383) (lf 3162383)))) (node (node (node (lf 147336437276676) (lf 3293521) (lf 15570108476) (lf 147336437276676)) (node (lf 106114751783085) (lf 810734804009386014) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 9150593959243499175976) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837104) (lf 108856349261875) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404369013426501156891) (lf 94567664214060) (lf 990876586591518746) (lf 10404369013426501156891)) (node (lf 4362543145) (lf 6641539518842936737816) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 1080966177230372916) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833403) (lf 8781280757807751200776) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225564) (lf 864783491928686632) (lf 1044931877553176624) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 7084324429206577840156) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 9150548947436481200212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14167680482238421467232) (lf 8560280116893024223240) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 7046766601) (lf 1035935129564659776) (lf 8707908146763358076998) (lf 7046766601)) (node (lf 876635) (lf 1008916278297755678) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 1112516660705427468) (lf 16040960235) (lf 16040960235)) (node (lf 3178785) (lf 891789697402585100) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 8781541968785162420236) (lf 155653)) (node (lf 128104447402121) (lf 116561655914580) (lf 1062970465587003472) (lf 128104447402121)) (node (lf 1925325) (lf 8486511167091189219358) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 1153057303689166860) (lf 16846282987) (lf 16846282987))) (node (node (lf 95118293082253) (lf 3244381) (lf 655428) (lf 95118293082253)) (node (lf 106114751783057) (lf 131951999713310) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798001593970114710) (lf 9150620980841263448104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 122057803939900) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 107215269789760) (lf 8560289133987883630618) (lf 120409073901723)) (node (lf 94300641436780481642561560) (lf 9297870665461944008728) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 140202833862871) (lf 954873084245606452) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816747) (lf 9127297032) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 1008913530189774888) (lf 8781641067768174051376) (lf 106113677910173)) (node (lf 1581121) (lf 6862999529118679597084) (lf 1581121) (lf 1581121)) (node (lf 129757943210210) (lf 9298185950421209350228) (lf 129757943210210) (lf 129757943210210)) (node (lf 141304359002361) (lf 8707863076682223829000) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597603) (lf 3506485) (lf 9445732841830971326476) (lf 1597603)) (node (lf 102266259734690) (lf 1144030866671910996) (lf 8707908158857985982556) (lf 102266259734690)) (node (lf 663631) (lf 7084324435803647606824) (lf 663631) (lf 663631)) (node (lf 132507057627309) (lf 14764703795) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 792721505079361672) (lf 3309929) (lf 15838576720) (lf 792721505079361672)) (node (lf 8855301943827497320592) (lf 1008900884195442732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853203) (lf 8265006130714777223212) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 135805256138820) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569869) (lf 878307490654584856) (lf 999887084515262496) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9150395792063801491480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 131954818629690) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 8191047997842755108872) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454617) (lf 1008913530458210348) (lf 1044956066809086012) (lf 123708011454617)) (node (lf 141300197744817) (lf 131954818383900) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 1117024664285020260) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250849) (lf 122055186694156) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 581639) (lf 3350935) (lf 130852219371546) (lf 581639)) (node (lf 11879686285) (lf 131956697751652) (lf 11879686285) (lf 11879686285)) (node (lf 22549364817) (lf 7084387486198430908456) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538449985582) (lf 98416626008090) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080563207) (lf 3506547) (lf 720660606801412122) (lf 2080563207)) (node (lf 12349513906) (lf 1135012668878323776) (lf 12349513906) (lf 12349513906)) (node (lf 12839492374438441861204) (lf 8486529189186280128556) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 127555362160720) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 109964250284060) (lf 8560280130087163756576) (lf 52229017165851)) (node (lf 35738221977629) (lf 8265105198911463276568) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838113) (lf 8265096213702441074752) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 8191147077034557440008) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6778429481) (lf 1135014320159031342) (lf 1044956066809086020) (lf 6778429481)) (node (lf 1630403) (lf 6346436652957855711262) (lf 1630403) (lf 1630403)) (node (lf 128108608659625) (lf 1112510063367127048) (lf 128108608659625) (lf 128108608659625)) (node (lf 3383707) (lf 8191075021639542636556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 3293511) (lf 120958090969136) (lf 92919001391241)) (node (lf 131404458762415) (lf 864774701003046936) (lf 131404458762415) (lf 131404458762415)) (node (lf 14765695186) (lf 131954818482216) (lf 14765695186) (lf 14765695186)) (node (lf 141303419363565) (lf 891811144321777712) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349897) (lf 3383707) (lf 891797393312874522) (lf 101715631349897)) (node (lf 1564823) (lf 139654084034686) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 131954818531374) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283625) (lf 5682227753418909384712) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 999903581619609750) (lf 1035935127282958366) (lf 96762392510512) (lf 999903581619609750)) (node (lf 4228341807) (lf 6641584557038233780252) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 1026938376207237206) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 8117459179931387346952) (lf 2105473) (lf 2105473))) (node (node (lf 11745419399) (lf 1008913531397734458) (lf 1062958370958999622) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 8486313008707584557086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835670185) (lf 76973800456204) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326223) (lf 1044912086343712780) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3408175) (lf 1044912086343876620) (lf 548871)) (node (lf 128105521160329) (lf 126457260564582) (lf 1071978764487606352) (lf 128105521160329)) (node (lf 1794243) (lf 9371954882630858309662) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 11811577904) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 3277151) (lf 15838576708) (lf 918828891648401540)) (node (lf 97318390276241) (lf 810740301567524904) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120967255) (lf 9372062974519473537064) (lf 8120967255) (lf 8120967255)) (node (lf 2007219) (lf 108856349327411) (lf 2007219) (lf 2007219))) (node (node (lf 981886983818403986) (lf 123158389719136) (lf 8117360113933724549152) (lf 981886983818403986)) (node (lf 16711622837) (lf 8486258962213521129496) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 1080987067951611956) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 120955406614536) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 131954482937896) (lf 8707908134668730171440) (lf 123705863954585)) (node (lf 35738222010401) (lf 8412526031313100505116) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 9445777875628221857800) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 73733) (lf 3424567) (lf 8781713105571002810380) (lf 73733)) (node (lf 128655344124066) (lf 131955758227542) (lf 8707908159957497610334) (lf 128655344124066)) (node (lf 7449862223) (lf 6641611585233067819048) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167084) (lf 15570108467) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96767761850504) (lf 3260781) (lf 127558113624156) (lf 96767761850504)) (node (lf 434227) (lf 1135001673762045996) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 9298023798844391161900) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 140746078847027) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478164998020239958028) (lf 1008913529116033048) (lf 1153009474127560736) (lf 10478164998020239958028)) (node (lf 1126004372998078618) (lf 8412553050711841521688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 1080987068354265146) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180253) (lf 720650711196762120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8265006124671624773776) (lf 131954482970668) (lf 999907975236206660) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 8486511165991677591580) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 806221308240166920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171700960) (lf 140746884644876) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 108862389141536) (lf 13355786375)) (node (lf 129754184654988) (lf 131956831969382) (lf 129754184654988) (lf 129754184654988)) (node (lf 102157552558725185994768402) (lf 9297996775047603634216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192058031) (lf 1062947928685772826) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 3424633) (lf 8560009910810986151962) (lf 10268893319)) (node (lf 516153) (lf 126457260146790) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 1080990365949673516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 1062970470351863900) (lf 991351) (lf 991351))) (node (node (lf 6375596059) (lf 1026927927893983260) (lf 8560289137286418513952) (lf 6375596059)) (node (lf 68723839311901) (lf 9150593950447406153752) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490593) (lf 9298167925027583557696) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985967) (lf 891787497708158984) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773348923201055637508) (lf 954870335466537012) (lf 1044957166320730180) (lf 10773348923201055637508)) (node (lf 1459212463387459588) (lf 9297915704756752678942) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835915977) (lf 1071955126732570632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 9445453618654073847820) (lf 3326217) (lf 3326217)))) (node (node (node (lf 6198790635083801870468) (lf 3244363) (lf 130853695766576) (lf 6198790635083801870468)) (node (lf 1450033) (lf 810733704497758236) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8265096200508301541416) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1044931877552939056) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165808427144) (lf 3539327) (lf 1044919782925172762) (lf 101165808427144)) (node (lf 2023575) (lf 6862891440528599253016) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 9150620984139798331438) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 630578719186059272) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749213) (lf 1135014319085289502) (lf 1062946276330995760) (lf 35736342749213)) (node (lf 8523341871) (lf 8412471988117571960860) (lf 8523341871) (lf 8523341871)) (node (lf 7315693667) (lf 1144037464077221984) (lf 7315693667) (lf 7315693667)) (node (lf 70927023808609) (lf 9445624753240890982408) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3288670247) (lf 1135014320964337722) (lf 8560280150977884684358) (lf 3288670247)) (node (lf 13490503816) (lf 8264979101420431556638) (lf 13490503816) (lf 13490503816)) (node (lf 9150666052579047833768) (lf 98415686582284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162395) (lf 76971183210508) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 8191345237617185357836) (lf 1204357)) (node (lf 1044936279962468488) (lf 139651400097918) (lf 1153049056546455632) (lf 1044936279962468488)) (node (lf 15906611405) (lf 9150620975343705309214) (lf 15906611405) (lf 15906611405)) (node (lf 1639370194860933164) (lf 557107) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 148439304486918) (lf 3457381) (lf 120959567364166) (lf 148439304486918)) (node (lf 132503030833297) (lf 1008898685172187176) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 900818893063749676) (lf 6510256153) (lf 6510256153)) (node (lf 2056419) (lf 5369266227) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 16107724944) (lf 8781442900588476366880) (lf 33537319477275)) (node (lf 12416524441) (lf 1080958478769815576) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 9150620987438333214772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727732019293) (lf 130851011411976) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521223381137) (lf 1135014319756378152) (lf 122052099473468) (lf 88521223381137)) (node (lf 35737953509409) (lf 7084387479601361141788) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214782563847118798886) (lf 1117024664016584800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 84671790792716) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 565253) (lf 3309881) (lf 96767358402586) (lf 565253)) (node (lf 7315267629) (lf 1026943873429831776) (lf 9445795937305731367006) (lf 7315267629)) (node (lf 16040714439) (lf 7084360464600666636328) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007367613317292) (lf 15839158380) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10109185075051814371347) (lf 3211631) (lf 127558247841886) (lf 10109185075051814371347)) (node (lf 1482931) (lf 109963243552820) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 131954818514988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 990900781685899334) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506840682637) (lf 1116999920173121560) (lf 8781541979780278698016) (lf 121506840682637)) (node (lf 68723839311931) (lf 954873082366558232) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 9150611983537613340730) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527069) (lf 8560009900915381501960) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368227) (lf 878300895061114926) (lf 1153030364848504900) (lf 1368227)) (node (lf 1153027620231119008) (lf 1080989265364287516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500755045) (lf 806241099449761800) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770504547611443392) (lf 693631313797922828) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 127554087092256) (lf 22541666164741)) (node (lf 7449485359) (lf 136355549569144) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 9150449844055423057960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 891800691847618592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 3187075) (lf 8117360110635189665818) (lf 10671546503)) (node (lf 1564857) (lf 131955623592020) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 9298276000423524368428) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 1153042459476811868) (lf 2040055) (lf 2040055))) (node (node (lf 88521357615255) (lf 1134992876326379548) (lf 8707908125872637149216) (lf 88521357615255)) (node (lf 68723570745373) (lf 9298194924635115274264) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 1135039060378615872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358756543) (lf 891787497708224520) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3154452519) (lf 1035935128759353396) (lf 1062977062656868420) (lf 3154452519)) (node (lf 12027736550504854511682) (lf 1080958479172468766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388489) (lf 9396215820) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260685) (lf 8117360102938608271372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379454317793767399558) (lf 3211601) (lf 655420) (lf 7379454317793767399558)) (node (lf 1369121227842879528) (lf 954848892573876252) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5839052823) (lf 9150548923247225389096) (lf 5839052823) (lf 5839052823)) (node (lf 141303419314353) (lf 4563894323) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738724379) (lf 107212853870620) (lf 8191246166121964421146) (lf 50031738724379)) (node (lf 3825639465) (lf 9297861658262689251352) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 900822192135553076) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 8190984947447971807240) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293661) (lf 878300894658461736) (lf 8191246178216592326704) (lf 53330676293661)) (node (lf 12953575583) (lf 9297915703657241051164) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1117019164847833190) (lf 7047258181) (lf 7047258181)) (node (lf 70926889590849) (lf 1071931485487497224) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 7046832169) (lf 963877535526600768) (lf 8707863110767084290118) (lf 7046832169)) (node (lf 15570903176) (lf 8265006123018195828766) (lf 15570903176) (lf 15570903176)) (node (lf 7315742819) (lf 1044912086343639052) (lf 7315742819) (lf 7315742819)) (node (lf 3490077) (lf 1062926485121695756) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 9445723834631716569100) (lf 1335431)) (node (lf 12550791341) (lf 1035944475614822484) (lf 8560289170271767347292) (lf 12550791341)) (node (lf 1695823) (lf 9298275992726942973982) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 13289021510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 3424615) (lf 140750776959046) (lf 88520417976457)) (node (lf 132504104607889) (lf 810742500590780460) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376104027) (lf 9371756731943835041836) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 122052099473459) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569883) (lf 878287699444989976) (lf 1044923081459990560) (lf 51131384569883)) (node (lf 1531963) (lf 7896017195049270280216) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 8412580091001303466042) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727329366109) (lf 693629113969360904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863938193) (lf 878307491996762156) (lf 140746078847036) (lf 123705863938193)) (node (lf 96718788228421268288241712) (lf 9150422815860589019164) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608643271) (lf 9372063005305799114848) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 9395798028) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 73735) (lf 3440955) (lf 120956614574106) (lf 73735)) (node (lf 4094009357) (lf 1117015865977405536) (lf 9445804952201567518828) (lf 4094009357)) (node (lf 184724396580942) (lf 1080962877890134056) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324271) (lf 17180917811) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 3482023) (lf 129757942218856) (lf 1237015)) (node (lf 4094107701) (lf 1135009370343440442) (lf 4094107701) (lf 4094107701)) (node (lf 68725987057749) (lf 1080981569856520236) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 1062958375723958342) (lf 16712114357) (lf 16712114357))) (node (node (lf 120956816408716) (lf 878294296783290396) (lf 1044923081460154400) (lf 120956816408716)) (node (lf 33539064438813) (lf 1117002668952191000) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555735073) (lf 9298276008120105762874) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606910172) (lf 792708305771692040) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6778363939) (lf 1026927929101942830) (lf 129749620490308) (lf 6778363939)) (node (lf 1597507) (lf 9298194926834138529820) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760168) (lf 74772159815688) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3252619) (lf 720652910220017676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3162439) (lf 11811651632) (lf 110511187370119)) (node (lf 11879702695) (lf 1144050657881211000) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 963880282695057448) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762365821102) (lf 1071944680231256096) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 3416479) (lf 891797393312808986) (lf 1677910025)) (node (lf 1564851) (lf 131956697333860) (lf 1564851) (lf 1564851)) (node (lf 121510330736797) (lf 8264979110216524578862) (lf 121510330736797) (lf 121510330736797)) (node (lf 2039929) (lf 1071986465699643500) (lf 2039929) (lf 2039929))) (node (node (lf 122608365609119) (lf 109964250300446) (lf 9445804910420125663264) (lf 122608365609119)) (node (lf 4362592315) (lf 8412426952121298173980) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 131955624050772) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 1044909887320522760) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745435815) (lf 1144021519816441908) (lf 1153052355081388100) (lf 11745435815)) (node (lf 127008023060679) (lf 9150368773764572102686) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 806241099718197260) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211535) (lf 8781442889593360089100) (lf 3211535) (lf 3211535)))) (node (node (node (lf 147337511018500) (lf 3342673) (lf 15838576700) (lf 147337511018500)) (node (lf 97318524526737) (lf 837756401773658142) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568553951430) (lf 9298167911833444024360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804336) (lf 108863664209980) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10404369013426501148690) (lf 107213927612460) (lf 999883785980477466) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 6862900447727854010392) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 9150422829054728552500) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 9445363544462503018504) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225560) (lf 878307491728326696) (lf 1062946276331094064) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 8264916049926136627228) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132963) (lf 8412724220483030745172) (lf 130307766132963) (lf 130307766132963)) (node (lf 14167680482238421467200) (lf 8707854069482969071624) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 57727649128457) (lf 131954483134528) (lf 8781713137456840015942) (lf 57727649128457)) (node (lf 1486246157188972610) (lf 131954818400286) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 1062947927746248716) (lf 15906726115) (lf 15906726115)) (node (lf 3211553) (lf 8117459182130410602508) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 9445624755439914237964) (lf 286725)) (node (lf 101716705222793) (lf 117661167542358) (lf 1071977664975962192) (lf 101716705222793)) (node (lf 1695939) (lf 1080987066475216926) (lf 1695939) (lf 1695939)) (node (lf 1958123) (lf 12013748250) (lf 1958123) (lf 1958123))) (node (node (lf 112711552868493) (lf 3277149) (lf 14764703812) (lf 112711552868493)) (node (lf 132504104607919) (lf 1134993977180651550) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272597) (lf 1117024660258488360) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 129754385449020) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759250) (lf 13423370384) (lf 792721499911225376) (lf 837756402579759250)) (node (lf 12953526453) (lf 6641584554839210524696) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 963880283500363828) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816731) (lf 9127362568) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 1026927928699289640) (lf 8560289146082511536176) (lf 123705863954589)) (node (lf 35738356260913) (lf 7084360458003596869660) (lf 35738356260913) (lf 35738356260913)) (node (lf 134155989721314) (lf 9298194957620464107604) (lf 134155989721314) (lf 134155989721314)) (node (lf 141304359002353) (lf 8781650052977196253192) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 8707908114877520871436) (lf 873787397950718084)) (node (lf 128654538801314) (lf 1008923977362178134) (lf 9445777921807710224476) (lf 128654538801314)) (node (lf 6375989319) (lf 900814494748737576) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590573) (lf 14765416540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87970662154376) (lf 3178861) (lf 15972810832) (lf 87970662154376)) (node (lf 8855301943827497287824) (lf 1026915282704957484) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846135515) (lf 8412580083304722071596) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 129754385449028) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799962124) (lf 109964250251288) (lf 1044923081460056096) (lf 10478020867438799962124)) (node (lf 11585104750433446281242) (lf 9297969744653746339864) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690051105) (lf 1117002671233892410) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852565098911132447113276) (lf 8707556831907562078216) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454609) (lf 1026927928967725100) (lf 1071977664975962172) (lf 123708011454609)) (node (lf 141300197744801) (lf 1080980469271134236) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008828350631) (lf 1135039062794535012) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303956250817) (lf 127552744914956) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 96767761055776) (lf 4764917767)) (node (lf 15906250925) (lf 1117018065000661092) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 8264979106917989695528) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538181550126) (lf 1112497969947000858) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 3252619) (lf 720660607338283034) (lf 5838725143)) (node (lf 134152768102578) (lf 116561655496788) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406669852) (lf 1080989266438029356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 130853897093200) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214846487) (lf 954870333855924252) (lf 8707854082677108604960) (lf 2214846487)) (node (lf 68723839311925) (lf 8412679151501408124952) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 8412670166292385923136) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 8560081958509419560968) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6778331141) (lf 878304193998700596) (lf 1062970465587003460) (lf 6778331141)) (node (lf 1728707) (lf 8264898036627138740254) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 1044933528968298504) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 8560009903114404757516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 122057602613296) (lf 110511187435657)) (node (lf 16040452263) (lf 954846693550620696) (lf 16040452263) (lf 16040452263)) (node (lf 16376307922) (lf 1117002670025932840) (lf 16376307922) (lf 16376307922)) (node (lf 132507192107185) (lf 891809491229130800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87971199107208) (lf 3408255) (lf 84667764604954) (lf 87971199107208)) (node (lf 2023615) (lf 1144050654458658936) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 8486511175887282241582) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956185273) (lf 5903588682303826657288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581552459926) (lf 131951999082526) (lf 990888681219326000) (lf 999903581552459926)) (node (lf 4228341791) (lf 6862945485923151052828) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 1117010368754810966) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 8191246156226359771144) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503581351) (lf 1035935129162006586) (lf 1071965570347958342) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 1080962877219045406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 135799081828364) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391763) (lf 1062926485121630220) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 286739) (lf 3440943) (lf 1062926485121794060) (lf 286739)) (node (lf 828759099802173576) (lf 16107765955) (lf 1153043558988234832) (lf 828759099802173576)) (node (lf 1925315) (lf 1080989265498505246) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 12013928496) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918828892453732493) (lf 3318163) (lf 15972810820) (lf 918828892453732493)) (node (lf 132503030833321) (lf 837761899331797032) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 9372080988917983051816) (lf 6510272537) (lf 6510272537)) (node (lf 2056439) (lf 108863664209988) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952621714) (lf 125357412974692) (lf 8191147090228696973344) (lf 981886983952621714)) (node (lf 12953526441) (lf 9150341748868272947224) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579599) (lf 9298167918430513791028) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072701) (lf 122054918258696) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910161) (lf 1116985074618228776) (lf 8781713125362212110384) (lf 106113677910161)) (node (lf 35738221944865) (lf 8486313007608072929308) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273482311) (lf 9150621006130030886998) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304358969569) (lf 8781713103371979554824) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 9445795892225754628108) (lf 4630585349)) (node (lf 1417261) (lf 1117010368419266646) (lf 8781695136252470034526) (lf 1417261)) (node (lf 778319) (lf 8264925063722461151272) (lf 778319) (lf 778319)) (node (lf 8855504637150434525356) (lf 15570722920) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721505079361672) (lf 3309933) (lf 129757136912476) (lf 792721505079361672)) (node (lf 483379) (lf 131953073455150) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 9371810775139363586092) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 140749501890628) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223397517) (lf 1026927927625547800) (lf 891800692518862880) (lf 88521223397517)) (node (lf 35738222026805) (lf 8486340027006813945880) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 9150593969139103825978) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 720650712538939400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8265006124671624741008) (lf 1116999921515298860) (lf 1044943972181000260) (lf 8265006124671624741008)) (node (lf 141300197630113) (lf 1080987066340999196) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 9127223304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700928) (lf 5903651734897633214476) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 10738073632) (lf 13355901063)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9371783751342576058408) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 1071955127940530202) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 3449251) (lf 792718201376342042) (lf 14429659287)) (node (lf 417831) (lf 16107765904) (lf 417831) (lf 417831)) (node (lf 139103053766869) (lf 1117024660526923820) (lf 139103053766869) (lf 139103053766869)) (node (lf 1040503) (lf 1062970466325332060) (lf 1040503) (lf 1040503))) (node (node (lf 6375596055) (lf 1035935127148740636) (lf 8707863089876363362336) (lf 6375596055)) (node (lf 33538661785629) (lf 8486529178191163850776) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 9371954901322555981888) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985951) (lf 990866690986704904) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10773348927599370584068) (lf 963877534721294388) (lf 1062971565098647620) (lf 10773348927599370584068)) (node (lf 1459221259480481796) (lf 7084324430306089467934) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915945) (lf 1153019920025387016) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 792710504794947596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379382255801213173892) (lf 3293515) (lf 140749300564016) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 837755302262030364) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054867) (lf 9150539916047970631720) (lf 6376054867) (lf 6376054867)) (node (lf 141303419347177) (lf 1044933531652653104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 3277185) (lf 1062934181703090202) (lf 1269787)) (node (lf 9076653869361316282518) (lf 7895909108658213191704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701915) (lf 9298194936729743179822) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521933496) (lf 7305541231908302716936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342749209) (lf 1144021518340046878) (lf 1071953475719954480) (lf 35736342749209)) (node (lf 8523341855) (lf 8486258964412544385052) (lf 8523341855) (lf 8523341855)) (node (lf 6778806341) (lf 1035953272043389028) (lf 6778806341) (lf 6778806341)) (node (lf 70927023808577) (lf 990866690986868744) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2751782921) (lf 1144021520219095098) (lf 8707854103567829532742) (lf 2751782921)) (node (lf 127556839325832) (lf 8412553054010376405022) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052578913616040) (lf 135799081926668) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195163) (lf 990868890010025996) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 8560280119092047478796) (lf 1335429)) (node (lf 8560118009301034123400) (lf 963886881576763476) (lf 1071986461069115472) (lf 8560118009301034123400)) (node (lf 14832738445) (lf 9298194927933650157598) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517228) (lf 1466436) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 148439304617990) (lf 3539301) (lf 122059079008326) (lf 148439304617990)) (node (lf 106114751733905) (lf 1026913083681701928) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120868889) (lf 8412526040109193527340) (lf 8120868889) (lf 8120868889)) (node (lf 2056403) (lf 12013142084) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 136352529252472) (lf 87965494116384) (lf 51129505521691)) (node (lf 16711622825) (lf 9150359763266782461976) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 1135039059573309492) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492573) (lf 140746616209416) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677893785) (lf 1144021519011135528) (lf 127550328700988) (lf 106113677893785)) (node (lf 70922862534705) (lf 8264979100320919928860) (lf 70922862534705) (lf 70922862534705)) (node (lf 108203214755541699262988326) (lf 1135039062526099552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358772929) (lf 87970325725196) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 10335256602) (lf 9463472261)) (node (lf 33538393350157) (lf 1035951072684589152) (lf 9445804944504986124382) (lf 33538393350157)) (node (lf 16040845519) (lf 900818892795314216) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 16577822828) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3285391) (lf 129757271130206) (lf 10403111059)) (node (lf 1532083) (lf 1135006071808557108) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 8412670155297269645356) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 1112510067527876678) (lf 16980582645) (lf 16980582645))) (node (node (lf 87971467575436) (lf 1135014318682636312) (lf 9445624766435030515744) (lf 87971467575436)) (node (lf 33539064504365) (lf 963880281621315608) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 9298185936127558189114) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131228) (lf 8707583853505326350344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1859747) (lf 878307492130979886) (lf 120952453726276) (lf 1859747)) (node (lf 1153027620231053472) (lf 9150611967044938924060) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731273498665) (lf 98415417982984) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482761497348356702400) (lf 8117261023746805940236) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188963496369373188) (lf 3260741) (lf 129753110380576) (lf 1188963496369373188)) (node (lf 7449468967) (lf 138554572824700) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9298023796645367906344) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 98417028759584) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429708439) (lf 3219847) (lf 8560081968405024210970) (lf 14429708439)) (node (lf 1515687) (lf 1135023663994601556) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 9372062976718496792620) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 1044957166320730163) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282395) (lf 1135014318951071772) (lf 8781695102167609573408) (lf 105014166282395)) (node (lf 95509714830349899919687724) (lf 6641539521041959993372) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140752589668512) (lf 1144046259633373248) (lf 140752589668512) (lf 140752589668512)) (node (lf 140204578824415) (lf 74772159954952) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912548903) (lf 131954483036212) (lf 1071984262045827140) (lf 6912548903)) (node (lf 12027664488512300269574) (lf 9150359766565317345310) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 16577036300) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 8191147079233580695564) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793767399556) (lf 3244369) (lf 14764703804) (lf 7379454317793767399556)) (node (lf 1369129474381430828) (lf 756691608480841758) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232641470535) (lf 8486511172588747358248) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837160) (lf 12013043772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 50029859659795) (lf 107212988088350) (lf 8560181047596826542106) (lf 50029859659795)) (node (lf 3825639449) (lf 6198817661073102192664) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 8264979113515059462196) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 8559919828922833928200) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293657) (lf 837761894164414504) (lf 8560181059691454447664) (lf 53330676293657)) (node (lf 17114341567) (lf 6641602571436743295004) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 136355549610104) (lf 7852630117) (lf 7852630117)) (node (lf 70926889394241) (lf 1152996279988125704) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3825541129) (lf 1008913531800387648) (lf 8781650087062056714310) (lf 3825541129)) (node (lf 745551) (lf 1080969474288910366) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 1044933529236733964) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 1071933684510654476) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 8560289126291302236172) (lf 1597575)) (node (lf 12550774947) (lf 131955624009812) (lf 8707863122861712195676) (lf 12550774947)) (node (lf 5436465223) (lf 6420241649148895789096) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 655411) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316510998665) (lf 3457383) (lf 14764703824) (lf 97316510998665)) (node (lf 7084346957107568115856) (lf 864785696119324716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869851) (lf 7084387488397454164012) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 122057803939908) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 878294296514854936) (lf 891800691847757856) (lf 33537319477261)) (node (lf 34638710399003) (lf 8264952076524132401176) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 1080969476167958586) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 7305604282303086018568) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454621) (lf 109964250415148) (lf 990900775847247932) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 8412580074508629049372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777095) (lf 9372081019704308629600) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224686305) (lf 108861046964236) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 122056126218266) (lf 4764803079)) (node (lf 7315365933) (lf 1135030264486920288) (lf 7315365933) (lf 7315365933)) (node (lf 22549241934) (lf 9150395800859894513704) (lf 22549241934) (lf 22549241934)) (node (lf 69826438291503) (lf 17181335680) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910035) (lf 3359091) (lf 130857722298476) (lf 1677910035)) (node (lf 7852204085) (lf 1008911879311720512) (lf 7852204085) (lf 7852204085)) (node (lf 53332555767837) (lf 8412724198492798189612) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 1153030368271532102) (lf 16980549861) (lf 16980549861))) (node (node (lf 120957017759884) (lf 878300893853155356) (lf 1071944679627030560) (lf 120957017759884)) (node (lf 68723570860077) (lf 7896161310237346398232) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 954873085050912832) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 7305703361494888349704) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6778429475) (lf 1035935128356700206) (lf 130849266335812) (lf 6778429475)) (node (lf 565315) (lf 1135039057962696732) (lf 565315) (lf 565315)) (node (lf 1621361843598295080) (lf 98415418146824) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3318163) (lf 720652910756888588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 11811717168) (lf 92919001325701)) (node (lf 12819243183) (lf 1144052856904466556) (lf 12819243183) (lf 12819243183)) (node (lf 6241820741) (lf 1008916278968844328) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762097385646) (lf 1153057305031344160) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797321) (lf 3441021) (lf 990876586591354906) (lf 2214797321)) (node (lf 1466535) (lf 1135032460087623780) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 9150422825756193669166) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034793) (lf 1112519965682810988) (lf 8658034793) (lf 8658034793))) (node (node (lf 855771900802187414) (lf 963877533244899358) (lf 96761587138608) (lf 855771900802187414)) (node (lf 4362592303) (lf 1080950782456741916) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 1117009269243183188) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099733975230) (lf 1071931485487398920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503532199) (lf 878307492936286266) (lf 990900775847329862) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 6862999530218191224862) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 98415686418444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244303) (lf 76970377838604) (lf 3244303) (lf 3244303)))) (node (node (node (lf 147337511141389) (lf 3195219) (lf 15972810812) (lf 147337511141389)) (node (lf 106114751783081) (lf 864777999537930270) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951382) (lf 1080989266169593896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586608) (lf 108859637678140) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 102815008792731) (lf 107214061830190) (lf 1044919782925271066) (lf 102815008792731)) (node (lf 8120705081) (lf 8264852997332330070040) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 8265006135112823734324) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 84671522357256) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 109964250382376) (lf 8191345257408394657840) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 8412490002516081475612) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 1080987070099095636) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680482238421270592) (lf 8781641045777941495816) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 89464347826477860678582280) (lf 1116999922857476160) (lf 9445795924111591833670) (lf 89464347826477860678582280)) (node (lf 1695949) (lf 1117002669354844190) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 1071955127001006092) (lf 16846266603) (lf 16846266603)) (node (lf 3277089) (lf 8191246158425383026700) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 990868890010124300) (lf 155655)) (node (lf 128105521225897) (lf 123158725681248) (lf 1153042459476590672) (lf 128105521225897)) (node (lf 1794255) (lf 9150593953745941037086) (lf 1794255) (lf 1794255)) (node (lf 1925347) (lf 12013797408) (lf 1925347) (lf 1925347))) (node (node (lf 774704907479523460) (lf 3342685) (lf 14898937924) (lf 774704907479523460)) (node (lf 132503030849681) (lf 774711504548495400) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120885333) (lf 1135039058768003112) (lf 8120885333) (lf 8120885333)) (node (lf 2007267) (lf 130853897093180) (lf 2007267) (lf 2007267))) (node (node (lf 981871590655615122) (lf 116561319952468) (lf 7305703374689027883040) (lf 981871590655615122)) (node (lf 12416622761) (lf 6862945483724127797272) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 8412670159695316156468) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 108860778528776) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357598865) (lf 1035935127954047016) (lf 8707863098672456384560) (lf 88521357598865)) (node (lf 70922862583857) (lf 7896017197248293535772) (lf 70922862583857) (lf 70922862583857)) (node (lf 134156258156770) (lf 1135039061720793172) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304359002337) (lf 9445732839631948070920) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8781695091172493295628) (lf 1089541)) (node (lf 128655344124076) (lf 1026938375871692886) (lf 8781713149551467921500) (lf 128655344124076)) (node (lf 7449731143) (lf 8412490009113151242280) (lf 7449731143) (lf 7449731143)) (node (lf 139104127393965) (lf 14764925020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96766755176584) (lf 3195245) (lf 17180917840) (lf 96766755176584)) (node (lf 8855301943827363070096) (lf 131952939237420) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853147) (lf 1080969475228434476) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 130853897093188) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958042) (lf 954870333587488792) (lf 1062937480237973536) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 7896044216647034552344) (lf 12819325083) (lf 12819325083)) (node (lf 6510338129) (lf 8412724206189379584058) (lf 6510338129) (lf 6510338129)) (node (lf 141304224768237) (lf 8781343808202534502408) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8264866511433774596240) (lf 1035935128222482476) (lf 108857020432452) (lf 8264866511433774596240)) (node (lf 106115288670369) (lf 8265105201110486532124) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1117024664419237990) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 129751768203276) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10737909792) (lf 10134560903)) (node (lf 15906218125) (lf 1135032463510175844) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 1080966176425066536) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735787) (lf 98416626106394) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 3375481) (lf 720660608143589402) (lf 10268893331)) (node (lf 134152768102578) (lf 123158725263456) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861148) (lf 9150611975841031946284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 140749501890640) (lf 16443416757) (lf 16443416757))) (node (node (lf 4228128799) (lf 963877533110681628) (lf 8781641058972081029152) (lf 4228128799)) (node (lf 35738221912093) (lf 9150548914451132366872) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 1080987068756918336) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 8781442887394336833544) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6778429485) (lf 878307492533633076) (lf 1071977664975962180) (lf 6778429485)) (node (lf 1859779) (lf 1080956280149180446) (lf 1859779) (lf 1859779)) (node (lf 132506789404873) (lf 1112516660436992008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211529) (lf 8707583855704349605900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 127555160834096) (lf 110512261177481)) (node (lf 16040583343) (lf 131951597060120) (lf 16040583343) (lf 16040583343)) (node (lf 134155184283858) (lf 1144024267790204968) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363561) (lf 98418102501424) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101165808427158) (lf 3441023) (lf 990876586591420442) (lf 101165808427158)) (node (lf 1368215) (lf 5829873772398985314328) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 1080987067548958766) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284712) (lf 6493884492663606050824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1318945) (lf 131954482855966) (lf 999895880608284720) (lf 1318945)) (node (lf 8523341883) (lf 7084306414808068325404) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 131956429357152) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 8707754990291166740488) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8486285992611741450374) (lf 131954483085370) (lf 1153030364848586822) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 9150395795362336374814) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 891811141905858572) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424531) (lf 1071933684510588940) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 9518817198302440767492) (lf 3506479) (lf 1071933684510752780) (lf 9518817198302440767492)) (node (lf 1044936280432255142) (lf 136352865214584) (lf 1062977062656868432) (lf 1044936280432255142)) (node (lf 1925339) (lf 9150611968144450551838) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 491571) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828892453707908) (lf 3342687) (lf 17180917828) (lf 918828892453707908)) (node (lf 106114751766673) (lf 864783497096069160) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885273) (lf 6862999537914772619308) (lf 8120885273) (lf 8120885273)) (node (lf 2023635) (lf 108859637678148) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 126456924602470) (lf 8560081971703559094304) (lf 1286173)) (node (lf 12953526425) (lf 7822194189957278826520) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 1080989266974900276) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 127552476479496) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863954577) (lf 1116999921246863400) (lf 108856349327420) (lf 123705863954577)) (node (lf 70922862567473) (lf 1080962877084827676) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029942616135) (lf 1080989269927690336) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 9445795890026731372552) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 106501) (lf 3506487) (lf 9445804899425009385484) (lf 106501)) (node (lf 4094042157) (lf 1135024766928781398) (lf 9445777922907221852254) (lf 4094042157)) (node (lf 909391) (lf 9150368779262130241576) (lf 909391) (lf 909391)) (node (lf 9298240007368015970476) (lf 15570231400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1812127763) (lf 3342701) (lf 130856648556636) (lf 1812127763)) (node (lf 417827) (lf 837768496401563700) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 954873083708735532) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 108863664291910) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682651) (lf 1035935126880305176) (lf 8117459193125526880288) (lf 121506840682651)) (node (lf 35738222026797) (lf 9150422813661565763608) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 9298167921729048674362) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8117288043145546956808) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8265006124671490523280) (lf 1135014320024813612) (lf 1062958370958917700) (lf 8265006124671490523280)) (node (lf 869299194036617376) (lf 9298167905236374257692) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 12013600776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 693631312455745548) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 120957017227296) (lf 13356032135)) (node (lf 3288719399) (lf 1135033563021803622) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 900825489865179176) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 87965494042656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 3473785) (lf 7305703371390492999706) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 136352864796792) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 1135039059036438572) (lf 121510733455517) (lf 121510733455517)) (node (lf 974951) (lf 1071977669606621276) (lf 974951) (lf 974951))) (node (node (lf 6375858207) (lf 131954482839580) (lf 8781650066171335786528) (lf 6375858207)) (node (lf 68723570810925) (lf 1080989265095852056) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668572) (lf 1080989267780206656) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887647) (lf 1044909887320457224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348927599370633220) (lf 1008913530995081268) (lf 1071978764487606340) (lf 10773348927599370633220)) (node (lf 11953940565910645915652) (lf 7822194193255813709854) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 9395658764) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379454313395251101828) (lf 3342667) (lf 557116) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 864776900026302492) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151175) (lf 9298113868637915480104) (lf 5839151175) (lf 5839151175)) (node (lf 132507057856689) (lf 1044931878560006192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 17044376608787) (lf 3309953) (lf 1071941381092048922) (lf 17044376608787)) (node (lf 1515577) (lf 8264843990133075312664) (lf 1515577) (lf 1515577)) (node (lf 53332690034719) (lf 1144046258425413678) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153058410315186360) (lf 630578719991365640) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293663) (lf 878296496611885096) (lf 891809488611885104) (lf 53330676293663)) (node (lf 12953575611) (lf 1080956280014962716) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 131956697792612) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 999873890375827464) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 3825606697) (lf 109964250579008) (lf 8781641079862801956934) (lf 3825606697)) (node (lf 127556839325832) (lf 1080966175753977886) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 999876089398845452) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 999876089398984716) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 8707854071681992327180) (lf 1597573)) (node (lf 1044936280432255112) (lf 1008922877850550356) (lf 1153051255569743952) (lf 1044936280432255112)) (node (lf 15906480269) (lf 1135039058096914462) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944845590572) (lf 2023492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 148439304618014) (lf 3359079) (lf 129755660517446) (lf 148439304618014)) (node (lf 132504104607913) (lf 131952670801960) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 1080962878158569516) (lf 8120967193) (lf 8120967193)) (node (lf 2056371) (lf 7986610244) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 138551552508028) (lf 891800691847692320) (lf 33537051025421)) (node (lf 16711622809) (lf 6862972505321892069400) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 9298276004821570879540) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492541) (lf 6493947543058389352456) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863938201) (lf 878300894926897196) (lf 129749620391996) (lf 123705863938201)) (node (lf 70922862469153) (lf 8412553052910864777244) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563297027211302) (lf 1144046261780856928) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224751857) (lf 96766418878476) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 9396355205) (lf 3359035) (lf 10335322138) (lf 9396355205)) (node (lf 59927477755949) (lf 131956428505155) (lf 8781713156148537688168) (lf 59927477755949)) (node (lf 130856783569094) (lf 8264952085320225423400) (lf 130856783569094) (lf 130856783569094)) (node (lf 69826438324327) (lf 15972810803) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 3309935) (lf 130856782774366) (lf 14161240211)) (node (lf 1466531) (lf 864793392700719162) (lf 1466531) (lf 1466531)) (node (lf 53332555816989) (lf 1080980470344876076) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114405) (lf 999907980940656710) (lf 16712114405) (lf 16712114405))) (node (node (lf 120957017759898) (lf 1144021517937393688) (lf 990879885126402080) (lf 120957017759898)) (node (lf 33539064504349) (lf 1008916277895102488) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321697) (lf 9150620990736868098106) (lf 6510321697) (lf 6510321697)) (node (lf 1153060609606975724) (lf 8781370829800298774536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6778331171) (lf 109964250431534) (lf 122052099571780) (lf 6778331171)) (node (lf 9445602264933327044768) (lf 9298185919634883772444) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500754985) (lf 74771354509320) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 8559982881516640485388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972292462395396) (lf 3293509) (lf 130852622024736) (lf 1188972292462395396)) (node (lf 7449600047) (lf 139654084452478) (lf 7449600047) (lf 7449600047)) (node (lf 6241820755) (lf 9371810772940340330536) (lf 6241820755) (lf 6241820755)) (node (lf 9372026984762366017710) (lf 1062947929088426016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 8707655920994969059354) (lf 7895918115861830975622)) (node (lf 1515671) (lf 131956428898400) (lf 1515671) (lf 1515671)) (node (lf 123709890863261) (lf 9372080991117006307372) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023655) (lf 1112518865902731368) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326811) (lf 1144021518205829148) (lf 8781713116566119088160) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 6862900449926877265948) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589652128) (lf 1008922878186094676) (lf 140752589652128) (lf 140752589652128)) (node (lf 140203773386943) (lf 990866690986770440) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912598055) (lf 1116999922052169780) (lf 1153049056546455620) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 8264925058224903012382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 806229005090111500) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326221) (lf 8560081960708442816524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3260753) (lf 14898937916) (lf 1155085)) (node (lf 1369129474381414440) (lf 774706006990356510) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976631495) (lf 1080987067146305576) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085498367919587504) (lf 16576446524) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404368998033204142098) (lf 107213659177000) (lf 8707755000186771390490) (lf 10404368998033204142098)) (node (lf 8120639541) (lf 6346391613663047041048) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 8412553066105004310580) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833435) (lf 8707493781512778776584) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756950164884652056) (lf 878304193193394216) (lf 990888681219424304) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 6862963500321660567580) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 8265105231896812109908) (lf 7315693637) (lf 7315693637)) (node (lf 70926620958785) (lf 8191345235418162102280) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7046897705) (lf 1026927930309902400) (lf 9445732873716808532038) (lf 7046897705)) (node (lf 876623) (lf 963880282023968798) (lf 876623) (lf 876623)) (node (lf 7449960547) (lf 1044912087350706188) (lf 7449960547) (lf 7449960547)) (node (lf 3490079) (lf 1152998479011282956) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 8707863078881247084556) (lf 1335443)) (node (lf 15772115117) (lf 1117009268907638868) (lf 8781650099156684619868) (lf 15772115117)) (node (lf 6376005711) (lf 6641602578033813061672) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823917) (lf 1466448) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773261) (lf 3506535) (lf 14898937936) (lf 97317584773261)) (node (lf 8855301943827497320616) (lf 109962706681900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087579) (lf 1080966176693501996) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 135804584968260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521677) (lf 878296495538143256) (lf 87966299488288) (lf 51129505521677)) (node (lf 67624059232283) (lf 8412526029114077249560) (lf 67624059232283) (lf 67624059232283)) (node (lf 6510338141) (lf 963880283903017018) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658419804) (lf 693629114774667272) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677861009) (lf 954870334929666092) (lf 1044943972181000252) (lf 106113677861009)) (node (lf 96718788228421268019740704) (lf 1080969474154692636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777063) (lf 1080990369707769956) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686273) (lf 9395896332) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 188423) (lf 3522875) (lf 127553684439066) (lf 188423)) (node (lf 7315234829) (lf 1144037463741677664) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 9297969753449839362088) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 98416625942554) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 3391859) (lf 140753327095916) (lf 2080579607)) (node (lf 7852236853) (lf 1026926277821235264) (lf 7852236853) (lf 7852236853)) (node (lf 68725987057693) (lf 1080987067414741036) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 120958292295760) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 878304192388087836) (lf 1153009474127659040) (lf 1302559)) (node (lf 68723570860061) (lf 8265096191712208519192) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 963880284305670208) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609204256988) (lf 792708306576998408) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3557138473) (lf 131954482987054) (lf 140746078945348) (lf 3557138473)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 74774777298952) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 720652911562194956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 108863462883376) (lf 110511187370117)) (node (lf 16040468655) (lf 711652313672171544) (lf 16040468655) (lf 16040468655)) (node (lf 7852499029) (lf 1026930677478359080) (lf 7852499029) (lf 7852499029)) (node (lf 9372022478413690945710) (lf 98418102403120) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 1044919782925107226) (lf 10330428900450345598984)) (node (lf 1466519) (lf 136355549151352) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 1080969475362652206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8121032761) (lf 1153052358504087662) (lf 8121032761) (lf 8121032761))) (node (node (lf 999887088878043286) (lf 1008913529518686238) (lf 1062946276330930224) (lf 999887088878043286)) (node (lf 4362592287) (lf 9150296715071022415900) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 1135023667752697940) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 1152996279988027400) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419427) (lf 109964250529850) (lf 999907975236288582) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 8264952079822667284510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 76970377764876) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260687) (lf 891789696731414540) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1206988891270258692) (lf 3178845) (lf 17180917820) (lf 1206988891270258692)) (node (lf 97318524493969) (lf 1008893187614048286) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108003719927611542) (lf 9298185926231953539112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 120958292295740) (lf 1007715) (lf 1007715))) (node (node (lf 120407194837147) (lf 107214464483380) (lf 1071941381092147226) (lf 120407194837147)) (node (lf 8120639529) (lf 8412426949922274918424) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 8412580087702768582708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 87970057289736) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 954870334661230632) (lf 8560280138883256778800) (lf 88521357631641)) (node (lf 17114325167) (lf 1080958479038251036) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 9150593983432754987092) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680482238152835136) (lf 9445723832432693313544) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 97318121824393) (lf 1135014321366990912) (lf 999920069864292432) (lf 97318121824393)) (node (lf 1679555) (lf 8265105202209998159902) (lf 1679555) (lf 1679555)) (node (lf 1941739) (lf 1071933685114978316) (lf 1941739) (lf 1941739)) (node (lf 3326241) (lf 8560181039900245147660) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p38973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4efe34386930e794ef63a7865aa7771ad439e53b9878e1a7a9d7c12d275e02229dbcc4b065a30fa9dac30f075d4ece29184c6a7630c341d853af8802041a9d6c38304e94eae207822aa753108c84853a783e615c40e553a5895a04329d1c8430fad1ff645a87fca74318141258226a73f2354440539d8c0a196a9cdc6050456008c20853999136233447353978a82110a455c8ab251e131a9cac60508214e4e2508516a71f12843a7938ea72312849c7c5470a2d4e3629c8442a71315249c4538b8a8a110a9c4c4150266128428b84e109ca1d549c3c6bf0e6d4e1609084c6a707181411553818a7e110a9bfc4ad020d4df63eb884310f6110a9bdc13301114de6014807aa6ef110c9bac27726e7206443c537187ee4d529b7c6d90daa146a9b6c6d90daa14429b5c2dd0d3616aa451c8a307994da601480568fdf22d43f753678cd6196a9b2c5411f794d8e2a09120a6c31d3c28b535f8d724ae29aec1f325394d569aa807aa6b71c7412081230c2a496c03e5359874a0eac176535785720adc0125355a4b618529a9c5330a8245029a8c53320254d3e3da864f0f5d483629f91c89033223440c5207a69e481c29385332441481e9a792070a3e48329a7c5290a7e14d48ff534d80264d2e20b808ea513104c944534983aa48fa456c53b0885146644688ac8a2b14642038514a68f19343238410a68b034423e52cb8daa0dec965475d8daa1d729a1c7010e6d0b16159830905891f663ec88d30f894d0616b82d302c94cfe2a484e490df21bc1fd533d877a00c421d83cb26772144439533980624cde03d933588764cce3eb884310f54cc61ba83b088c71b4c23147c9918a1f22377c6d30622177437752eb8da61bba470d2eb11c14cbe3ed932d91aa229a939c6d324e54b3696682c0a6570c5c93953298bbe4c7a993c3750f260eda191c2ad01e20c8a992c2ad06454c8e16b82d302b94c8642288e391c6238298fc6d3062a1ba298ec49f029603da98dc19d07694c660cc83b4a62f4c3403d53158fb6214646a8850a6270ef4987c031261e01e2231c5e308c54c4606a844d889a11fa987c3cb261b1f5c4218858a617217c46287dca6132224469887090432334410483791c620da983c2d3041d4c1608c9036a6071724980c1dd0b594bfe8248f9b022240da97ec57b0d3d05860b082c0a58f1b4c18a92c6a5f71b4c2ec86e8a5f31b4c9634c71855a0d9407886cb060202fc63852f78da60c5435a85df0dd14bd61bf8658a5bb1af496e52f3861a0dd414b83b098e305441678c710fe9209609190788f831f0441242c185560b02978c6d50df61d62977c2b3060a1b0416252ed829640c2975c8e3118d202645d8808a5d3188439d52e7897a03c481d52e59092232e46688caa5c71af439c42c985660b22970c5d30cf94b7e37d8736a5bb187439b4161903e23220afc15f05c6058296dc2930cf94b663e792d791aa1fea96ad035023241d2969c6c10e71212e3e0884a913b22ec44e52d18da61adc96782d50dd122f636986bb06161ba23e1c7c3117a1a02967c55f0b594b36423881f91b6207a965c7070eb9209e3e18827059d4b26422889791c6225a963c6b50dd14b1636282c68fd321141cc47bf8f7e1fa2961c2b50daa1c1c34f42c785660b1a960c363257f1bd4190c2ad06414af644b88e3100d4aee37d875a962b031c0744b0f962a124458752b9889a119239fc4a7020d0b0e15982c28e771cfc342873a96cf2d9c619833718854ade17e82f718654ad636c80cd089a11f2959c6d30d6e2d1a958c6bf0e79499e1ae8c6b873e162616792671089160e3698c6a87731b5c0f085630b5503ae2c186870b11039607582d701c90ed61dc82d307694abe39887b509be0c5435c86eca55b0b4c1708212a5571b0c2bf52a9862608521d4c3a907460bb2451c8570b761ef63de88a2a5274a4c94a92a79152214e4628852a54b0b841d84c7386221bba638c8cd10550f861e183e088d31b4c231c3150ddd085e231868908d1084610882d5042d2d1e18a86ec96834a945a08b47090a2d2a636c3170ddd31ae18b86ec98d331a46398c79090a31b2634cc6918e2121c6354c698916124463452a5a5462d0c2438b3ea547122c2488b3ca5431adc373529f81aa143c1c0847d0d2a1d7294ec02f046201ec94dc27325331f3c46a8814a52f097c32c5295877a15bc01683cc8f7701ec3e887bb10a60f32949c56f0c254a463e9928f916a2212946c3bd0aee00cc1e6528b805607e402b52898bfe1042943c2470c594a1642b8805911a2012941c4a90d3d4a06021927f84a6025293ec2470c5d49ee256841083b307641074803805e200c03d5279806649de0f89275807a015a939c6b50dd549c601981f30ae6072a937c01b002a0824037526d861e0eda935c8db117d216e469885aa4d30b3c40e926791c6209a932c043012949561c086fb24a9498e3e6926191a61f6292fc0e105d91fae46987eaa4bb1fb446a87daa4b722b444687d49007072c3e888c5100549662b88612a4af12ec3558722a4ab1b5428387870eb9494e1bd87070655494636a8653249f07942d74da79b4e32162da8c84a49b07742d5524b85164926041824aa48f033423e4201840e08041764d8d8d9e1b446c6524586b60d7466e5243809a0f92920c2f1065a0e6a91fc55b0b2548f617882fb1645) (ReplayFast.packedGroup 6 0x214c1e654698cce230c3a79468a91b1d3c288548b8e120caaa44c2ed290f033c0698024a90b4984049548388ca139aa40c7150c3151fe04f824328fa0054043547d8486509a93dc43524f551ee1268094a8f3147c262547780960092a3ac7150c2951ce01581f100ad51c6a0383cca8df11c43e2885b07a94e2621a9388a86f50dc035546d8486021aa35c03b24fd51a62078654a8cf097c1525465875a02840d654638142082415252c9a5920e721ecc65f0a2a162c23583d8a8c300c4a2fc45d079551761d6866b0549516e41f88eaa8b318541fc84c6a8af12b446154558fce239aa29c58f07ad51460f48056a85306cc0f353e5a85249929efc02900f14f1e01883caa78318149c7c43326d7167432c53618076024a9a4c03b00a94abe01d80948b3f167c0f352a380f6000404a5241808648fe23883d4a3cb094c9324c8582964c74638c007012523be2f882530c8523b62ce83e0840b07fc10282ec91b7010c1ea48d988264aba451c3bd1145235629993de91a7107421e48cd877a4f92462c16918e11eee1de87ba918710d49b048c1886a4f0245fc6cf269122ee3638464916b125c95148b18d9e48fa2cac6cf0b29165e36785968b271b3c2c943cb877a0f2a1e7c3bd079d0f261de83c8879b0ef41e646e18d961b823a3c6cd0e8d1d2636687488e8b1b343a243d9877e0f62192c2ad06490f4e1df83d287af0efc1eb48938b6632121eac3bf07a922461ad9240909b479420e93c6908710d49c7483f909a20fa408c84d102120d646688348fcf23343f340b3919a02ca415c84310551f8e42187e288972354225483391aa20ca007c8d5001d200646a88008fe722443f9488d9176224a444c8db117d1ee646d87b890fb236c46c483991b620e23f8c8db0fe10c0e446830290db22344774841911a2102435c8b511d9217e462885e905b234c41647b791a61eda434c8d31161219e46988888d03230c340483591821a02225c87d08950fee43583fa906721a41fd482f90da0fea416c86707f50c0e4198302905720d418142cf905e0b3a414c82d059d1f9e41582ce8fcb20a416740b38fce02ca3dcc7e50165003e3dc800e8f6f1edc007526588524992995c6d326551bbe3d286eea6031b5c98053038dae4c0a9a2c45126894aee36a92baa5f70c5497d52d18b7e4b42967c6d7259d4bce3c992f2a56f0bfc95b529f8daa4a7a636c6d318d94a8636992a098e71b4c6394b478da62d1a1f2c3c307c90f761e183dca4870f0c92147598daa1d6291ec2fd24791d8636a87608eb71b543ad4453878a114a376c6d30dd91ba636986e88dcf1b4c373475f8daa1d7a05cc2b901711bae36986ea8b5b1b5c2d6524f8dae493a2d7c6d70b5d16a636b85a8a49b1b5c92645ab8dae16aa1f1c3c307c50f7e1e183de8acb0f1c2b252478db2491a23dc6d908f5120e36c848288fb1b6423e44818db21202348c69126d54bde3cb92f6a56717649594d8d8d963632a27c45509c1222e45a888aa89b007c10e810aa80f21443e347cf80f61f3c46a9406a89710cc2085421894a5082a24c47107f60f5443488d510b9511e1fe840709c122de44688b6a88b1d0c32154438ae21862a1cc09f082a50e23ddc031047e15dc3dd54418e0208a2a1fc7c70fb6015404980d9027e069aa1bc047286d50f62c585e6a877027c20a81332873090c0465431813650c2a1bc04905d94dee20a937aa86b0b3c41588cd101a0962a19c435094215242895431882a04cca17c03501111f2e42187ca8faf1f5c421887b087950b6097873ea85714b421f5429849a089203ac20900e701cc0088074a84f181412f8224a84b1c742635423807a4fea935c2cf0d0249ac414542189461a7aa0fc0310f754fae29593caa3cb479421284272415082e10582eca18f431c08e93eaa18f3efc08b90c6a7872a842498a6090630b3c4268830a7771ec49dd87b28fdb23543f652d78c0e4f0a440d2d71101430e37187b49f5f430c7dd8faf022a3f82861d0c30222047c86e50c3a2320464861541d8f8e506e46a87cea83339fc74082eca82f0f142085415872e41fa8cdd1910e2a466aa09c22b24a70ad4929541193ea28043b589fc910b221445a8854a81f1c143ae540d8e3a185294cd29904ed502e16980e8a8134a6413a54078f8e0152a00c11d1f4543261b9940102c53ed61da8a6e86570ad41bc832a9f5b3eb408e811302423ed27d6d0c90246046c7d650c99f82045c86448ab87ee0fd438e88aaa80b07cc0e55403856a0caaa00c2d7075d11fe36c847ea7ff0e3413a53fd8f9e23543e393fb81ba01529fcc6090d3d4ea621493a8a7134e3c9c453f78dca1eca44dc8cd11354fd63028226a7e73e7c091909c9037210c40d53f18356069c9f7c30f076122ae4558614a7db020c54148bf917e1a023fbc8910fed4fae0898fb2a7d31c5c85353e7822640e29f2c0310ade1eea9f1c45d042e2b4a9f0c53709894f7e1fa845d08864f7626293dba73e21ca453c8a711aa21ca9ecc03126fb4df403d53d7861e0ebc17180e8a7ab117498953d385c60eba988c6d926214f461e3860708214f3e30486070d3d4cfe250933ea79b21ec3ffc8430ffd113636c844ca7970e340bc53c9a6b20bb437287b4a3cb4f1c8f2842b23bd4f1e210841f23e94f162568108a78706d411553618a964d829e0c7570a2d)) (q (ReplayFast.packedGroup 6 0x1b2262d291098958fe439843cac7b126c20f8832ac774cccb08563987b6197ab1bc7d12836214c43983cb0876115428e84e2ac6b010c1eb44e984a61902271c4e3080213a2b19c533087558c6088823900f958be19383290eb55876a0d92612c3a01e2b16c0312b91555601a9554ac571d0c2805629895a055c2895627a4be531ab12c2472c4717fc1145621910a1322b0fc3cb110a1312a63c0a1298d58760008092ac37007c114561988ba130ab0bc03d07a95856299845d0876584e99d83caac2300c403c5555882e55525a3c75f0eb20b4c37fc6850dd518ce2f18b468c5718ac201863283bf00949ab81df05d91bf637e86ff0821583e1b58744ac1b16cc45848ed87ce012c476560b882a04cc27056098f661ec435a8b46ab2f00bc2b89596a83f0ef4a0f56078df24c92b02c36f2805580e35584c10e4558063798744abff1aac17d8345058157f63c2837f0c9e4aea6b9c7691ae30d841ce4d6d8c921d7a347c6830d1e1192632c0fd065531866b68c6518c216cc62f4d6d9ae216e42db8d6c9ae335cc2da8d70abf70fdc43a843cabf3108c21e95b5012957de2fc862eabeb1bec3ae53b389364ecaaf9c09f011957c62508435082157be017823f00f557b6210843cabd7234caf4d5b524c9579eaf19452abcb522c9c155e3ab3e234aaf0c7431b2d577e08f959d2b59577629c8438ab7f04b4adf55db89c213a424c870d2bb320b44528614aa5317e4a948410abaf103c31655d5825e574e25384e0aba3151ca4655cfab6a10eaae6d5cb266656b2ae5c0292b93047c03c55c78f92508aae2d5a70875570e0999510ab83129c08555bf82ae069aa46c43529195216a4287c4ab7b1b4c2f255bb8e621534272840f0c5156e61d682a6ab6f0504ad8c4232b6210eaadac7e310f556ce4168870ab6321c49309360ab5f050404955ad8a7610eaad5c8710871548e01595232b53234cad3c7cb10f5569600787e58f721f92ac7d58f07ad568e39884deab4310e4acfc85f10e956769998078ab374f6c265559990f210f2acbc61324b601eaacac0292b27234c999807aab231274419558f8b6a49d2ac6c273012e562e9308812ab13151c272558788620f82ac2d2612ad5560e2568162a8bf00b4a2f55818fb621441e5557f8bf2196a98ac02d08524d8498a83ccaafb0f3442b8859100a1f2c0e5957b8012015aab3c02d2acd55e63809402a8df00aca3754cf882e533aabbd285039555d622e93e1110a0f2aab9c7cb00ad559eab39278aae3157c34f460989561822417c519105d55be0198577079d55b63068832aad7010c2148092aad31f6c9cf93e0aacf1f1c2bb8851079955963f1952e82ef03740bb556384a6025aab0c10701060892aa4c0352a9149fe217927eaabf10540988088aabb0bdc370555b89ca138435f86fd0d3d5566383837b0eb5555e43e8720aaab0274aa9c249011555463f188868c131824208554f890a0f52aa6c14126c105de01d8176aa97090c0475549813a551e121808aa7c311749f055458aee5492aa1c59929ad5506209862c9007159c401448181aa1202105c203041554fe2509288aa7b10ac416553ba9fa01faa82c11f2a0954e6228847ea8df508c01e842528dd54de3e3941b27bd54d61c1829ea8a7109ca2953fd80764ff2a82c3bf2a09201e413880703f9538e1e194e282ef0524295952f02ee54ce3fe87deaa631f14930952f885a0524049552d8bfe0914a95c66f0c5954a61e394d6aa4f010c21481410222024c9318078aa4b17c4309527b8bf249eaa91c1f924e9548606e9348aa3f00c42b7951da9fa01e2a8dc60524f523b621988ecaa33148c2615515882e5452a8bc03501360222a8ac247011d544e3ec8056aa23105c04f82490119543e2d083e2aa1b08c403d550b84a6540a2b2c1b50ac9539635d94e4aa1353ec9324075814201d2a83c6bb058d2ace03d8ab3037e2a42a82c45d261d540e216814b012d5406380832aa9ff153427254f9806208c4a7c54fda61a0f32a7dc7db283601ea2fdc5fd0bf61a7aa75c41329d553e698b94a0a9ef1b1c163549d90a25272a7ac1b50b0953ce33894f18e6218baa77c3d7049a162c32c54ed90be220aa75c62d0c621cc433d549b884e526aa74c4b10652042aa73c2450c594dae2fc84330cc24daaa69c42d29a5539618586eaa9c717e4a2554e187ae4c2c93254df846207c49bc941d26d153762ff82450449536e01481f92942501c9b454d9895e1a7aa6bc4130c52505e399872b2842505c34f54d5a83a4de2a69c14b0125534620b80350136533e123808aa99b0914104866f0541532e9319264a993506c03f54c7840a01aaa62c72d0d3d530e20994c18e6218a2a5fc03b00ad52f63da87b30df61d82a5dc37b0e0e1d8297ec57d25f952e61fe84090c5952de44e8828a96b093413954b38bf2199431654b1a8061a143498701295352a431754af8cde1612a35c42f28d552b62fc86610c5952a633794a8a4bf038c92f54ab88f2035aa3cc49b28f106e60dc87b6a953161431854a7a74601e2a52d4a30795526e2b9949aa947216c42754a18ae60f32a4fc1c1079952762b383cca9370f342c7884f10b60f5a1bbc3772805526627f888b10c1525e1d6854b05460a9c12e820501c20564a32549590ba506c03c549390b61f12a48c02d10a6517aa47c6131152) (q (ReplayFast.packedGroup 6 0x35e410c80249683069c1928b35099a2fec25384a1080e30ec35c8c470f5e1ed43a8866b0cce19240b2824b01aa50c49218b4097f7129c2508401081606341d283ad0112059417580d3019e009410c824b1af230ec6234b35864a069c25384a1081e101ca458229044e006c15b81b504ce059417580d528421cbc27186b91aee490c9a7818d00d60fac59a4325894e069c2078015064a522c1144325802a069c253832504be579259bc57720490c965fd8325034e128425380151822059406a8401166e56ec1254bfb864a2fec0d384a1094e0054608816501aa101ca188081035e522c59b87890f1e4e0c6bb92430bca2d061f68b34864b2fec11681a70942129c00a8c1102ca035417582df081e101c2b38c3b28422d042af83250cce15ec32c824d04be092ca188081035e0e0c3c484e308aa433a192c4a1034e129c00a8c1102ca0bac16f8c3b2842157c20380d51682159c1168325081e33dc32c824d01d61cc412384e308aa009cb2f4cf78cc603aa5fdc4a1034e129c00a8c1102ca0bac16f840f080e2fec61d94210abe1954331866701d530ee39786c309c52fee0d384a1094e0054608816501aa0bac16f840f0802101c59b865b2b76097c5fd84cd1a6230ea665c03b012130ee0d7879b11692fee20784070caa1284253934109c61eac35c8bfb284130461be837927052cee37996010e4621f44724b378cce19ac3318015034e129c2508407291634c49c181af04ce192c3d2816524860fa459acb3518222cdc2458b3a9823123c2468d68966b358459a84971ac90c9625084a7034e4d04207840b080e16c419284e30e621cbca45964b176e059416f82e705d6034c06794211af206d45a0825f004a08a41078c110b620fa2608c5b1081e101c69886ed035e1e243cf86550abe318a5dbc2e506fa35e25d0c26f03a6499a5cbc423012d2e2e2b88c5e864b0c9487b4b418b46490a192c4cd034e129c25084070d0e1b0c35c8c4729160c941d583a5075a059417380d501a625949d08d7701aa0b9c2d8924307d2083c63049658b62101ca18820f07e60f7c2d68c60864b129ca458c470b6212843d787b50ea21924327866b02ca4e8416b82e72862083c1f98c60834f129425384a1080206a41d696051682138c22a8c3b0d861ae43638c47034e199c1928965172e2e2c839907b20ee15bc0a5852718012e5e8418ba1210d2e2e5cb857317152e5e2b98b9701e234d41a88cf6972f30445f6833917c12e2e5db8b8b06722e5a5d0d31d10e249842938ba107e6545c9d0824d2a052fbe2938ba3883e11024b2c4a70942259481e4ae7a67610f24b2c4a7208240e481b856f083e1a0e21e933b07910c9625384a1216640fc192814b20f2045c7d290a12862149c1f98bf8864b052c5af8b59092e2b9a0d3cb4109c630ec3618c470d721a2c34181a9094e1294b0283ad074a0eac25184a10f56069c32993832742007c00d81b328620bb410680d708f616741ed8c63174640fa0d3cb4109c630ec3618c470d8e1ae434586830352129c2529605075a0e941d58383081e101c32c824d04ca0bb40d394312c9e083411685e507e649744b28324834f2d042718c3b0d86311c36386b90d0606a41d683a50756069a192c40f080e196412684a724ba2e8c5f741a7881e101c32c84e308aa06a425384a52c0a069c25184a1049608a400d8d7508f60f8405388ed00ce0c94665965c864b092c2718455064a332e665955c864b06a425384a52c0a12d485d81f3064959768c59069211653e47d34ccbacba333466585b319895976119905d0f763e5aaaed0bb20ce3e9484482392cb5311e20784010cc618a261dcb412cb92f1e353955c96df1f0446f4ae996d2125c5744325990e2f1c5b78c3b188e1bd4356833f01e21c941929663906e235a585c497161559861a8906eacbf42241e7884f10b249849d1807b24ca3ffab2ed0f709c5596e01893170795596620784072caf1b5c36a8654acab00aca5f564f881e10040478015045159361258228ab33045c03e556daada09d4833556d903221e498ec4230879497602683e0a32700ecafc50f789461192867d193219e435c87b5193a1160f24427926124ca593287bd05f24ca1f6c42883c920b9433e78490832122559c8304f17894e3c5c87a95eb21f93c5e81c90d7219e548c78b50d784ea4ea46c5c8192b3134c6040824a9a47103c203878f0f4a19525d0cba117f203c46904bfb8b321bb25f7d0d717de43da5abcb6116aa0ce45ab4965894e25945d190d521ea2fbe13a958b24c92e8e6918ba301e22fea4b2c4a712ca2fba60bcda51a620ce46874bef9b1640da4b2c4a112ca2fbc0a58d8b210d2fbe60b8be506722fba4b2c4a1093241cc21191932a06052c3ed8c17181a2594ab65193a326362e2b78d6e9aff540c92e931c9af34e0c96b82b7284135de329864b0f552d060d4840f080e1334397879b0f121e7c32a964f116b2d0445a8d77091a12246bf4d779af2124c6c548b5892a22d42478d76aca7499470d4d758816007c00d801501ae077a631cc631ade16e46ba56518026004406b564f8dae128c250847d05be50842d1847aac9b47cca8190f6ac971b6425384a101aa0594a4582db06fa4b5ca1056498be2108441653678e9e4d9aad9d5b3087d591e11c8614ac8b04fc289564398e203dab20c0350136) (ReplayFast.packedGroup 6 0xfac554832597ee3c5c53880f115710bce20080af001a2f3c69184cf006e129c25280cb29ee2f54b2782472862128495a87d7080e059c3b187b50f5e4d3c33386d50ea219249c192d7042203ac6c6801b002a06cc4b283e501120bb41f9818701762fdc8598bfd08e2338468f8c5b1a7e341415682f3174100de0658d23001a1f5c05784a5094e2f54192866314c259643618d7918762a842df8037018d0c96057800d179e129c2528bd5182e067c20384a11a464ad43eb93a104ca35dc192965915424d6492183eb15990c96333800d094e12945ea8bcf274235dc0578c17033e0e941c18d230fae4e8413283250d1e497a192d3a104ca4aa41f98acb2742093485083252ad9032e0068bcf015e1294253830f0f6a4d3c33180cb17aa4e82065c4011a46133c25080af001a0c3c3da866701c60fcc20384a3248e1ebc32483dd0626198c16c934f01961a1c9558c61061212942538bd527060054044818721662fdc5fe84711ac6316c0e18d0497fb052c87a4bf797f22ff42458bf69a47138c0998d228197129c20784071af2494c32f40c78816032c06380249acb41a430c8d6511521f2401580549acb57e479f4d3584be099c12594030451348e00680af094a129c2718bcf17aa065460bc7b5269e198c9d047d78d160ad45fd824d015e036425384a1182e464c74a8ec11c8e00b401d87d699ef4cec21d4c63805a015260bc68b056e103c15a82290d36305c2c2822d17f6093425384a11b5e50c44768e0519ee318c70a4cf79c0a37c4741811719ed318ea8187db28363744623c03100f5305e34582b517f6097c15b840f04520b4416f80af14c22c540744bb7884602525a0cc610c96318a58ad43104952aa633385ec8faf01543ec95028b7f099413382ec819f07cc63e400d819e02bc18b86ed0da630ec25284a708160034099943101d22c5416f82e30192032ca109403004a1664b278d23010206aa006c3170dda199c25184a1248e1b4c61d84a7081e101c3eb85d70b7e19641ee865504be494c1148aa9001a5082554c57b049500361168667081e101c2df86550f06196412686d309461194271810f19ee00323ebcc3b081e1f5ca1082b517f608a412f824b14c31cc462347d78b321592067c4a709421cbc35c86e30d6e138c623810f026629843eb8c17019e2a8e11c8b3495430994133925e94c302bc39786b909c606540c986e30d160c5c369840f080e097c335945d0f6219640ee875124be084a067cb41019d0c76a0d88732639033e84596110f9a42d46429040815f02bc25384a5019e04cc2688bb7063a09ac8768a6104722a849d08bd50dc634d2550c0cf21da0c74530823904d62edc057813309a2133c1258aa10dc63592550d34f03324f0c5514a61819e43b418e826b176e02bc09984d1099e43dc33386e30f6a06641258b351542298424a8aa8a1ef033c18e826b176e43b459a8d64a1db129c0678133021e128460b50cf90e210f260bcf9f1f463e4c2118c85063f149cad5431d976e02bc20784a7019e04cc268810f063a0c7c37186bb0fae0eb412f866b0f62494c113822d1aca3e9c7cc8c17207f15dc2b88ff09acb043c25384a11a6a01f43e68d65217635fe2b98d309acb473464290ec9a6b043c25384a1168301f4a0d8873263a01f43e690a116823214a8f91b6990b1fac930842d19092d06a8f90e48faf41843eb8f968fdf10f43f788768faf2d042118fe487571f5c03d431f863a2edc05784a7094a033c09984d1099e1b245e78bd527424d3c1d582c2863b1294067813309a202bc35b8bcf176e0c74267831e97ab494cb0287ae863f129c250906520663e5c35b814b20d2092c11f831e979f0eb433587b4976f02bc06784d1099e198c62386b70f6a06645338ad3092a2b7a57bc3ab286d22d62b783cc8ab3198cafb431f97aa2f3c24a8af6863b060c632934f274102be20780cf099e2edc5fd825f116a30ec69a8229045a02ba15fc3cd250a073a057c4d1099e04cc08780ae816307cc0f88f0e815f311c45a824d1aca00362538f9309423e5c2b38fa30932540c0a58d7f0fb6003400182b1016202bc3f688011f3237446e980f9284207340e5831d063e156417982bf03d649aa6b4c5671a6135962538d652072311c6b28d69085a3f963eb807c9aeb15eca104d698ace129c2508d3121d13596623824d1ac2159c2508d31210d3586a818d7f0fb6000ca6448b58db21b4c45a4d35976e2fec12f80cf0266103c61d964c9a6300c4a8e4cf799ee00c470a4acb95962a442db8ace99ef01fc3e692612ca530ee15b81b528412fee0698d78976f129c25280cf09a2494ca0196050f621ebc16986670dd9069e2d183e481a7103c20386d70daa197a067c4a7034e522c06780d30942129c0d39341081e100411482272c9e0adc0d981b504be099c10781650cce0baca10872f0dc657dc9a7818d154e0c961928b41847e2cd6118823b22bd0c967cb81d9846608bc7f240cf81a6128425381a72682522c19280cf0e5e138c5fd86b9035e4d3c3da828b2706199c0ec43258942129c0d380d329164d04200801518224e0c0b2826504be0b7c175820f041a545c1258731188e15ec61d942081a7069c25384a108160c9459a80d306f20874a43816481a72cd419281a7019e1cbc5a084e2819f129c250840b176e059417580d3019e)))) (q (q (ReplayFast.packedGroup 6 0xc5c37556dd849a57aab6dc4232c655b660189614adaf008c11256d588621042b69c0350486027404356d18aae359aa3cc45d28f150fe01d943ead9f104c2705491a9221f42aa0c5ff2a815aa620f96a8ad9b00eca9756cb8936131a3e1c7c311ae1c8ab64c23911994ee61e293b8aa6300eca9893faa52b07eca9e9294ad8f00b4b0a56c5805607c49e156c38d721b9ab60c3f90c255afeb3f87c4ad7b18143349296ad7700a4b5cc23f2c895ade1df849b084a20b2301c6590cae0e0430196b58a0e1d72b59c4a10a9210d446d56b190ea2a8ab57c03d247d2f569478bd4ad5b17fc112552183f25482648c415192155deabb83ccad5708b411256a98a5e10eaab9c42d012554f6ab98858a8b7126ca9e465d86ce1be4190945b0e89195e32e84090cad48fe212923ead4f1bd43914faf8d620b027d6cfad1f5d5a9635185b92d470bfc370568386ce5a0ab50c0d502c95a7e40287d500f55a7641b92bead3720dc40e56998d5a0b02b4bc5df08d15a5636082c6ad271e6c1889272ad231ad4373568f86fe1d7ab46c7690e8f1bcc3a354c782b2056ca63568b8e4621f4464544f885e513ab44d5b52a055a1e37c8746aa6f00a401d953700ad5a1636392b8ad071be427a8746ad0300fc02087e6aa0f0dcc1d9430b8616541ab3fc42921d959f61e183c51681242e4858024acf71e0c939567986221e3c99856778d72160ab3ac1e504d159ce3a9815b0a2d59c69859452acdf31b42348072911f1f8c447566d812e59aeac582749933326403e5669a6e609d2b33c27305f209d28cbd197046a3fcab32c22f27fd597e098808eacbb08d4091807caca721c4469564f80da1784035564d805e5432b25d46b24c221c4af6564580f65796a0d95d790e657b2ae9c42d2b47052c0c45513aa2651aaac7d2530a29561e11790b6aadb51ac129951caacb07c4a0547d7885a1f5aaaec1f12a4300aca05551dab1609caa87c40d0cbd53dead38442a9df1ca434f53c3807a4f0c469430986120b0aa27d44f0129536e025806ea99311ac1f254b18086514aa53c4030451522e21085390e3257749edd3db098d521e01f814501255216a428054a89f1f8445b8642a897006c1dc83e0a84b012c1f054218abe16a2a05c423007610f49e1d5a700ad49d601e92752926514a9d8c253253601f29b8c415026250ba048c14102f21fec3fc87ed24c2025c04883f5000e03da0a9c0b502a6041a9b4c30705854d3e09093ca974714845d153418842107c8e752b58802575a954c2ad06ca20c2942c1d50ab61652933c14726c14976016887310e221d4428885b0f92563c1e65243884210fa46dc42911b5457e2a080dd166943de2fc84132be2503c20850f591ce1d1a45acae7116943b6021926110b653bc04a50c3844a08a412e94b0a16f0e3413b4fd9a482010cab288649e2f127408a80f69daf0484292849b28493a0e01683ca91b7216c930804311b6024c23596449bf300ec0e093689af300eca6d461b8826103c30d84e69aef00f41eb4d65847201ea6b1c10f289d34fe11c93709a6b108c8524d23898e529c4434d1f895a11dc05b84529107220c682c853079133c625085472b451316262807c99c315049ec4ca1884242da608cc1102c53276027950e99334ccc4694c918262574a647cc850f9931a60c38512888314fc2204c5b833e01940724c3b894210c42884c17852a4ec25fec11719092fee016952097ef1ff45eac87708752f3e141822497030f0ca254b798ab649aa5bbc1112c212dd618783b29683033423f43598382070c1ac4b358076108cae28054806f00ec01b4acb87ae567c21e4ab9851e0ed2554c41d1547150421d4aa188d629c621488da94c3094c1394965884610ea3ebc14b26c11f3e11d807e8d0f1ccc39790be8ca71054099808c8b7f134c35f8734899f141c266c3810ebd0fc623f958708f90f763658301017e1f9a192c0690bc20fc2179c347069a0cec67841d983b208645ba832d16f108660ec8331066e32420c4c03b290a015a06cc2b301b2062464c833f16e907665bb8c8f068632720c4c0d906720cdc5c040d9856a0acc6508c8f06a22dda069caa303b1032e59a8fd8818f1cbc861403780521f3a006c0370e5e032c0638731094a129c250840f0496062461d82eb05b20b94b2c81650cce0032065c4a7081e101c12f866b17f602be929865a801b00dc39880eb018e1cbc268800d015e1294253840f0496032c0d58189036630ec10780d301b22d0403280a6831334d411240d99bf23a8c3dd8ed681971cbc25284a7081e1e7cb029659187608a2063d431015e129425380c728060b8ca0540c7806e1344a3f94310e5e1f5c00680af094e1284b278bfb045a093413282670312031c36b86530c9650843d985990b460e0c0cf9359019a0fb419240c78942129c05780370e5e2fec133818909a2593c10c824d001a51fc398822d2862133438687d70946103c2058407019650842b2856701d6199c32a87890356020406380b9004a00e406c95f91e11036606385bf0626491c20580b9004a00e412680d91aca07c4634418981920592074c02d28e2318a065c2eb05b203a201bc4a31a46119420080371a46133c05782f3033e022400884a1256a101c00684a7094a032c5ea8015270635dc1f28bcf28620994106824d03120e0cb27822d0d86) (q (ReplayFast.packedGroup 6 0x424ac16c07b0846010c3e693392cb6216caa7582b8aee5dac94658298aee1c5c30c5827883a10e2b5ec4352d7960969bc941d2691608e38b9072b04314fc9ec581f90a621d4b92581d8a7e2b5ac0dc3f70c29606636986d50f65605e9ab925eaea315bcba852938be24a4ac0ac3451535604e12d925eb0231d043d8580f883a5b62a33c3ad014219cc1049466b01b216c920580b80625b92c04d4d90219601e1fe8512b00b1154b09d6130879600e3ee885f2481536e1f394dab0035fec7b657ff80625ff621183aaa86f497ca1b57fb88ba596abfcc1b104555fde219859d2d79358ea0d88511ac54c3601884df09ca1154087930cafeb117482757f38d9a1b3c31f53f984564b5c9fc57f182225672b65c5252d955fbea0d887317dd5fb620f852726715fae097973aafd3129c08657e78d7a161a94dd29b1ac95f962109308afc71084b8f57e1806222d2befc8d32fbb4cccb2657db856a0adc9c157d9ac424a32bebc45d2c42517abeac84f28bd5f4e2a484a111815f469ac81aaaf9f1084b0a51fba3f65852bddd28d0aee08f4bdd57cd88fe146abe5c5332ee65f2621095aaae9f5d3c5f757c7914e10e2be2d25f041601aabe1c0eb15b55f062108f84af7f1b6436a8514af7b08dc38e8618af771c74bb557b98416497c03957b78b1e16ea9fbc54b0e9e4d649fb57b58a7e359abd9c71d0236131abc1c45d0a660ef45f788732f0658f2bd8c87517dd5ebe0ed820eaf5b229c30c57ab86e20ec2bd4d615202d5e9e1e68617a54e185abd2c38f227d5e8e38684e2aaf717c42138832a54700b49468577046607c442c92a30f9655eabd0c7a907695e7e2388a04af3b11ec502579b846e1c74aec579986ea1d7ab58c8532d615e5e2d383e4af2b234c631c41d10e621c443a885110b61f246318e82af272144a2f5791846e42dabc7c6670aad5e362908f30ab131284ac4578b846e5e2638e97878be21852bc2c2370e3a51660909458af070fe4428939f2f030f2430684c2aeff5a94bbec89d119d318eb0b848918c55dee44488990c0d5de601695c791a6571c43a57778e82197abbac0030fd63c5abb9c49d2c915dc62f89764aedf24c4529976d891e28aabb5c8572ed3146430c4cf799ee4a32bb3c5772ea102d605a8024aecb00cc2bb8233291d47ee210841d23f55d8e856976180665852bafc43d2ebb4dcc139575b91a65d6699d94aaaeaf00041ea5755a51a214c43a8aa8a7ff08dc9ff5753806622d2573d28d083a2b9aafdd28d006615dc11988532bf6523aba8c5f1291d5d3e439885125195d362979352ae97044c9e5540d846e5032ba4c57712195d1e45288690c7d57662f895d8ae8b1054b2f57438366167aba0d64910e15cfe28c8616ae7b04c4b9dc4a702115ce62bb82330c255cde1b983ae910304842928ed711024f2ab4fc4152d3d5cd61c88178ae6704748265731823a048c89b572fa52201fab96c401081e18bab95c4130c56186c3185729a09e048c8235727822e3bf2b92c42108814c3603f930d07955c8e24e849b1e453e1e29085391f0d5c861d6907e840f0e9c10382a6ae3f00c41d5571d9e7214e479754e78bfe539ab8dc421083a44cab8cc5210a724542b8bc6d707c95c561f4806eae27104c314840f09bd5ba61fe96e8ae2354acb54570f883e127c416570d85720ad40854d35884234d2910c52f0a8a4882a15c41f2855536625894d8ae1708a41bb8224ae13107cb0a570787965c1699d8442ac5b1004207863091ab58b408f941b10e62354ad6570388425b62b80d33500f15bfe34286930b095bf636c80d505d956f636b95bcadf715ccb7756f990d221c2a22c42b28895bde35e8584adeb1d0c57156f3806254ac46956b7ad6e21c2b78d33b174555de06480e68c770fdc31d52a3806655da5d0c2f917413f6621192a285e710a47ec421985e60862b46c41d2b5956ee20995baab2f08fcacb55dd88425772a4dc033293551a621a9468ace7152cb39524188524902accc2412b3100362a6800ca95700cca50444b80565282026c04d295502ce15880b287830f0422547b985621ee2b43c3612d1958d62149634ac0f0d9cb4352858b6a4a120d3c433034d515e1b39606917f055ca2b46078b6a22fa2b2c6070ac95bae36082c4819b033422653458db24d1297dc6b725f55ba6204862eadcf4cec98e56e3aa5610f2b4fc4a7170154ae99d83ccaa1b108c29f933c9c7710c41e1953e9c63129c09784e49c330e5c13a4e0f86e209a2705c873272d36b60188dad1c6215dc11f969f2dc536b6b738e23082600c42ff8e0f047636b470582452d3e08ec01882af05560734b7485672a5638aa6d6ce0f047617fcb738e2308265bac6d68031077a0ac415682af055654343ea87cd1032201442087b7039a49c402185671c5638644768e3704a65bc4314870d0e6238ec1aa56f18cda09d471dc38f1c755bbe1e696eda67657b2b75c031077a0ac4157803b0f6e1f349bc823b1c1d4c262f886408c77126c290863b17464c2428056e3847e5b8ab74c031055e0aac2b9823b03995b9e0188e1d2dcb108cb0a52f5a5ea19520aac155074206aa926c55f0b864932b71c2af055600bc0e64d63a78e358cb08532b8f324caa631c03d18c55b8620e8d76aa8b08ccaa256718a5611c421284fea503010c214967125014a76129929cadbf) (ReplayFast.packedGroup 6 0x498415b82b50572024c04a813f049a4eac08658f7826a38125fad6a717e939264568e48ad4f374409a96a71c0963d620a95489be337c4c79c871115937ee01a947697eb21c44568e2497cb4984438939694f7498453cc8712b5904d616d82df01da057409a814114f20adc15a82b30486088c14182871c222f4c5fa834117c929e615a82b314f629e47088335048629da09ac2db05be03b40ae8ddd022637ec0a080ed0d361a2c2c381351bc215dc5ad5857856e0ad4c2b58f1b1d638326f8d2610fd631c26ebc13f056a0ae46eb8149021a12b46f8558385b60b7c15a82b9020a560cb8653a5ab0a1f3274ec2b5057204fc0a081491c864e9474e4ec9856a0ae472493a51d9163be01696e4b1db123421d4ad58e3a2b52c75c2b7056a0914b1158e9849a4e0ac73cd791bf1639620994e2a8ef0adc15c83c328ed5a9e09898e294df21c44b24a6d8d5a5a9a535c2b5056629b4535832d14dd638e253970cb1c3020c09e525b847e57bc92d9524b1bf002cb2458dd82224362a2ac12128a9636e3da87b10dca1d4c17655e18aaa5782c6cd5590a2d635e45a8fa4b1ab00bcac958d3b1864a4426558d1aee621c2c3cc11d30f201f26bac57d1ae9633e2b8823d319b5494c65c519308906ee0dd87b6af635ec4b5758c98e6218aac63c02f047e564aaa9c4172aa549d601581f924e9515638e84ca87170e2ca2a58c5822e630e01787ceafe35fc4b5458c190ee2e8ac5fc67129cd62f629f8d90b17761e403d54f388120ff4a7957b190be5ec24d2c99703862692c5cc6950e6d62de2aa8d96b16b00bc7cd48a7914e549271ace351c660bb2b7dc0332df5228e2b988a2addb5bb4946576780665d9ab7bc3c707fe103431796f70c5962ce09e8106b1630f2cc57c45d1f4162b6a558fa4b157108420f9020b02f0c240394cc79fc6044c7e24cc39986309c2db8cc69dbb3b6c76e82ec80bf017cc0b52d5a5aa045c091903a950f00c4a0d885100f20f341e5810f150d62a696296950c55629625084130a8e6292c53c11f21516296398930ca44314ec910453d8a7a47faa23c40707fa511c9c384e4b0b7616c77f589fae4e3c0ac4ed261219d61ceac1810aa937010ca4d582588ba42b2b82cdf90f7652ac4298875263a428a78bc14b216931c60a08c711e2d4c3eb8294aaa4cf5b948554df983c600c485097fd192708ec83c4ab3879a0f2c543c56708aa5caa0f1c1e3150e2accb2d98a32cb63384bfa4ab3877a2acc84e904d023e628c9874ab395662354c4e4ab38476411a543cdf90826078c3378031150e61ca54dcc250386324a543c4132a5a159c01883cd10a621d411684130cde626c2ff89650c5e1cc411d90470a8a41fa0f1d2671bf2078cc4f803100f61f4442983cd014208243378245040e2a1c16181c31535078e6fc9267304a104c05082090cde00c4116952d040e0a842b382c3049a0f34427885924c24e8c932803104762acc1f3907083bf077c0f182ecb027047c83a5267a4ce00c4c09807b0fa2214c1e685672cb637e4a9684133147117484e5267b02637e4c12926700625b9478557138e621534b8958139bf2604cc4fd89f20e64274c50c12327a9627e01896e5313b08ec83a5813b026626e11d9072b02719bc2119813088217fcc4d4d69882618acb968d6909c9626e209822d0cde18bc398823b20fd604e209949d806252726fccdf90f76415485193970f7600c4439941b00f2047483d4df99bf21eec01890a31c6a38cc21196e5215a626c99c954d2fda14fc84b90b5217e0f9c21884a1309a59ccc098074b1371eecc4cc23b20f5625e06e90549bf337e43dd90a30f76499c7884df98f7637e2c4ad261312721c42204df9a14600c498e887310ea21443e483cd1bf23c42c48d4412e15623e1c8817d092a1e02c46c66f30fd622e35a87389f0f3e1c7bb852d1efd6206122862eae5f00c4091972f27671c649d9587380f61f444299880b0a30eb412282a6b05b103c2735825806201ec3e8885330e60f32a1ec56728795536018982ca4cf596c0189825084661423f2d54d24ce1f92c44c1b30455621e1d6829eb10b14d438c84ca9ad3043c6b45883823e4f52c40c3cd30ff159ca73587d90a621d49cb587b87ce0f7ac3cd41b10e62a8ac3bd70507995276a4e94e6a7f71f2c9fd58758e4e1a7ac39c5670cde61c620994e6b0db61b4a5f586f8cde52e2c36c24d03d20a7ac35c875088158ae217849f029658aac34c1492ad5619ec2488a72e49617e2428a70ae675ccc83950ed885210d4876426184c2617aabbc3172aed17ae36b86d30bd561962a093389c17506c70552978c0a4a5ac31c4d5042d6186b7383ccb0bf098c176585d8cd2097c150585b823a3c0a3e1c11f1e15112622487c2b0b349cc37586b909cd615e12f9382b0ab1d3c9cec25f27395276a4e8872b0a7596cc28c4932671613e211887310e221d4a0d92610f924f7c9b081692691464e1269192b09b0eb43399462b0970ad415b822aa1f3048c08b90f8b0931c5cbc35847afca22dcc22c8792bd95e9e2bb97a6b08715dc3095841885a20b2bb4d7690fa960fe02583e2b07b5dcc452583b8b361592bb5d76b0799371e6e38dc505d9209641290aaa90b00eca4258398936130aba0d7412bd960de2c597e4b06b108c98e95b5012d60ce1fc84c2b0631c5c570582f88ba))) (q (ReplayFast.packedGroup 6 0x344a9c4e5580ba39521ecc43507b154a6209952891b3606446c555b881e556aae5c7030821339e673968f1b2d4f860a0853708ba12749f0961f2eea21fa96cd2d92c214ff69fe95cab2bf506c4399632b2bb1814b4f4a7b883a29ec8f2595b8942582ac2fc85b30bd65662799076b2af010c3a7843529c3196c32a824d0b165382caac24d278164462119910b2a710b4930882d001654ba9b3c43526cd4cce99996dab2a309142ff841329e1653e210994d84620eaa638c87318e221c2ca5d759087961de2b99876b29300d4a8a5947848e18c2ca2c7312e5a53faca1c7f502a159560f89654b28310f4ad39348a93f00b43e48853293e52fa080c101045164fe015915e905f17c44179524b27b08cc0e5532faa4a4cbc8f2593b8caa4bd4a075793a8d65e4c3ed56478be2591ac9cc25326b9558e2179562b26f00b420e9614b26b108c45a80012bf164ce38a871d20fd64c6017807ab25f4c2c538592da8363592c95c6dd0a6a1de2c94c49d0a3e052ca4c59278c1a0f22c92c85b14e1648e0f993b0b243193c1bf875aa60b4c14842591fa9965932c8ed8251589646e11f908ab23362bc7cd5917b04a422ac8ac37d04d1644e3b2876b1a9509f613e830d2f5535466538ccf0ed23342688c0431fd133fe67f8d510682344267fc349069e33fa59bc573166d5476a8e8094af5f0a04bd75461882e643a56cc7d110a65182266c5310e8629fc2668ad8b223149c21d959f248153fe39894feb1834a3cc60590f825a545ac86c2472bed642e016915eb21310d432f86590e9e19f2b6ac4ad07865b52c83d6ff0c516416009951498e31fb49308c70b207498493f524d80960f84926806eb203055ca1658ff8cd64e72c2ac43530a963e604580152e1555c625484ab081e10d43a786630ab218b432a872d2ae15e1622a8562a7f7517c016803b27f621629efc53b2b5a21cc9cf932d2f09046608c93de99e31084b194563882633c20f0c1e10ac616b2c52c1412ad552662168471293229c2c22c2c1024e1fcc41157db8f4a1744374577b86221adc3d386ea972717449504b858d9e156cbbd4b83846208ec8ae469dadd2196a10cc69d0d1611820ecc1d904322e4c5c1832f17092e4e1a083351725497601e841d24ba10f2988c4a1291a4c444215669a4fe56d422156378df20c82b18c4130e621562b11c11900f102e622880d1017158760989438abc7090caf95573807655caac1c6b90dd551deaf196e09dbb386c76dc23f1c853aee017823f2b2e0fdc1d54e1b9c363852719c423255d386e71998eb1c353a96096951089a312b415a82b909a13a7621a93bc9c7b119426f4e1b9c3638cc01996251a3608b4bfe8e3d1b553a1640c98449c7b55946ed4e35805a36ba70dce331c36009c71e8e349cb304bcc714e3d884636c403d941b10e6585422097ed1c4a38f4c528e289caf17e420995f09c3738ccb128d1b28ee08b470d954d1ba1394615a82b9025a0412726c09524c221c4b194e43805e5ff271ad6251ba12afe16e82db05a20b7c71a44d182ae043209ac24d2fb5017655f8135056e0ad402e824d09a2094c9c18dfc89a3017412684d1026a0adc15a82531ca208e49c18e591c1601ecb1880011c863932728c2b7056a4e0c76d405d826a09acc7b822d1bae01726ecc87310e2506c9308fd89baf57e400097fc954705bc21f405d957e3764211805d012e49844388aa280bb05046eb405980ba01640124e07a79a05e26dac1f31d712ade9b98442956300c4698807b021e58da268ce1109a2107409a8e07071a0adc2ff82b5045609346d88a6bacd210f2268c4d1026a381c1c682b70bfe0ad4115824d1b622afc6f3811d281201f2313c81904e9134609a8e07071a09ac55f83c31a360adc2ff82b504560b6c16883af05ba0acc054826931e22ac455b84330c4e0cdc9ca8a6b09a204f26d8c22d1a350fd61fa961e9a370adc15a9622973b275419689e6957f58946d88dfb026a2afc7288ea51d1a107474e8043012639d43f0881927fe0adc15a824d04a64e0c7534abf8d361a2c09a8db11bf636d42c3826b05b60b4415b82b531ee08b41d78abf2bf63a1476e9383049a2f949324abf856a0acc75d8e7b0aee0e3467f8d1b173a2afa6dac1352bf6395a6d8cdb1026a09acc7b4db1826a63e46d8826b05b60b441d782dd041a08b41238db503e20ad41598a8b151a0cb4b0e4db59cea57ec7424db184d60b6c16883af05ba083434d868b056636c46da822f071a2a74ac198f1157e18942c358fd868630c2c7dc38d133563e609a826b015563de16e82db056e0ad411182290c0a09a2c78c2b505665a9e5588ab706722b0a76ec2dd05b60b4416f8edd04a65a9abf4c2532bf15d2612695f8ab17562c9ff56a7871a435ab12c2b7056a58925cec33701062e72b0ec2b50566308c5b38083151d560e54781c315614eae1a2833319f13b261238228826b383470398f10269392e01483aa9c9321ccb0e88709c87108cac1810f00fa1f34a0d926110e6024ca97813f1c8656b47644bf58052457a09acbf50269390e15a82b92fd12fd6b828e14826b1a6c34581351ba25a9c5fa93ab013a00d4a3b8e430072010c9ab8ebb0b0e5d247464e4388464984049813f31ee392c724887310a24a3472158f7856a0ae408684012a914eae5fa842331ee4eac01d8daea757) (q (ReplayFast.packedGroup 6 0x36d61358dfb006a0b7416893a9026a083c6fa803900864d5c6da88f69beb57e476181351cfd375e15c8e471bea375c761813526b93ade02184291cff07cca8e4dd78572391c6eb8df59bd637d42118135087a21e440c81f304e5375e09a8dd69c8f36ac55f82b930ae399c7368ddb08465f8472f4dc785ba0b6c16882df0ae2371a6e6c41f075536ae30586651c36399a20dc1f105ba0b6c16882df03e6371a15cc6690cc22afc20d8e0d2bf60ae46d5841a9b7363a4a8e4dab9b7234fe15b82b5199700ecc7495f88ca31c5cc15441b857236f43338ec70cd2399c09a803b083602543f0881904ea0e3c839441b8cd204d415c8dbd0cce3b1c3308651157e34fc42b8dab0fc23afc20d8cca9b57517c74a441b827e10a475783c3085a3b0420d82b5082a5cf425093471c8e4e4c0a085491ca934fe1fb851930461852328cabf0ca2399c6f58ec71b7a00a49bc803b0f9a49846d598231a7d36ae15b82b531d20252328c6511c0236ac01d8dcd24c221c49c04dcd856e0ad46e64e4b8846392a6e6d8e9176d194615b82b5270609343288dcd084639a66ec84408ca34de43e692611c650ae633386610cd20ae44768abf0ca241b47318e6708460174a188e690e2a14e421f887310e24cb4930861524ca17bc126984a8ca323b455f86970d160b4415b82b527060934bd58737275219447578ec720e649941c7966a8ca30ad4159805d2862026c328907f1da263c438e8de7956a0cb455d46518ca239ec73f92650a72573a328c38f31e10ae633486610cce676c4768abf056e0ad49c1824d0ca2193cc8f82b92bd6379a15cd5ef283621cc3e69261056e0ae4a658ebd08462edc04b843f007204fc28e852d3396145c75b591f9cce37acc8f8eaeb3b723b455f82b7056a009c9c1824d33b6399c6f58eaf29963592cedd9db1cbe3784c8f8e8caf471f541e7851908aa5e8c30c59db9bae57ec6ed59d98a1e0e0406a875d0d2a120ac76c369017e209a9a4c03b08461f1c42e8873269263b41ea40e9807603a298bcd2d01e2301a1e7c031262e0f3acebc70b27716756170820ea95f52bc2c359d386c60c8234ec5f90d3967463829282b39f405c2bb8fecb39b15c48b4594188466502a4dcfed1ff6526c80c59cb88160092ce4c2312fd9671e01a934ab38b0a14a6e59c39dce07e47eb59c183461ea41db432386ca0c8acdfc4f506da1d1acdec943004961ce03299bc96db2db4c398bb496db66fc5b585b316d966fe2db85b91761543e202950eb37b067c05659bb803e08aacdcc1a32f414d4e4709606a1cf149c9a950c5b3724314890811321cd66e68c890d9022a4452862c12102364312cdbd073023640e2cdac33f305966ce1fe84010a2d5e5e83f90770a5a41ca027c04f08665e5acd5d1d71bf240a2c16c77120fd53861ff840b09c14b5696a99ab1f31432ea709194a18f100cc164cc7a18e41ca088c111198e3eda088c11121be04748654111822e044488d59b1a1d6465408b8ff0b35f1b4c36a87aa82bb05748cd907a82bb1c6438b91c4820b04140ae4da39b46294acd6c7bb20f566ae96a8f9302363e82c39cbb90b6a2dc2082d8730209369e011822a9b4716e44c54c819902369c6d15715898212fc50b56058e0258122cfc1e70b3e169cb8a5197a32e08dc11c8fdcb22b645411a8241230d64567ea8237203d076e0ed9914901720e440559a9a8f253b491f59a7829656c2cd2c8d33347567c53859a1aeb22fbac27c029309d4ff601493fca9330524292849b2931667e3029908b33b00bc99b599b80665b92cccc1312a29665e02195e6a9f700c4a7d952ea9c337e47f152a1808610a4a7046e78dce4a8435a8628acbf1054124965f332b0054a3e599388460504c79c09324c263cacc8c1492ac5663e211884f10a6498442d88752ad629c4279843ab31b4b2c32b598b886a594eb3f9652b313097c9fa598789a6085a7d7c3371f5d6616381875887eb11741fa9614b2e7104c25087310ac6139422a9972b30719b40e45981821e5452c3ac031024654eaacdc1db04d1555e29d959b2b5917ee3538bc72aae23220e7c5ff044d07260e485fb0e5a15f431541c98c5a18bc2be857b30e900160e78005039165fe384970ab2fb65f48bf81f11ef165f60f981f91e81528e2bb85712385352e92094a325193436cba91248a0b34341968d4a8903141424046998d321a4c259597b8aee65d48a9488388ba220c26557a780665e9acbcc6850d26161ab04d6090549367e0a48141220532066cf8c7d0b6632026cfc5b90b6e367acbac5710ae6449acb2c2e105a6083294ac02d252937c62118df0a6274c4ca0d996532e965deab595b5304d65d64399826b2e7043c989549580525254b1a597190e65b6acb7c23b075565ae088996ab2db000445a57f180625fc2be4d6492f9165ae64287cd16ed229e4539242b2d3567c221596791b6103cb3f525b8aee496acb2d85f0f99658ea5f87c710a2112acb0c5130a2a12acc904307860e5a52635c6cf05f2075463552cd85e24b346b853f986524fe20b0c6a702c22f1a972d2e5178d656e43896a8b22754bcada96a8a4ef00ac93b57db83e207cc7a757d38eda644aa7fc41329fd29b619c8a6cae870994ba1574d82ce5d32b8cc53b2e3123be21788eeaeeb1524cad563786225f6ab0fc3672c6d54e60ad97d281a3) (ReplayFast.packedGroup 6 0x1a5ec01952e8d23126c2908d228ceb1d3c9dd44d18332354a25cd4d52515020604084b9045a63da25cd8eb157e020411e8e108447529caa44213847e08f46ee40d9b1965e1a040c4d101b2084c6f5824301b2020426882131bd6027401a82b7056a529c045421389a20364c758abf20e600bc25c85f101b2565c10993548103134425c80d9010236f46f5802931d62afc2f893552b2e41cc109cec30e2e19cc763408189a212e406c82b7056a02043378dbd1d2a2afc217803b0be215dc30988a524c2090ca3d822281033a54040869101b21a6c34582dd05a21a5c37494af042619d41248ec30ae6330a33ac697010219d234bc4b901b219c46de8ec325262afa268c4b909a2385470d85f10aee38d4a478e1a8b035d9c70d44d189a2160476e8de08b03386c3dd8dd089a3036470d84b909a219ccbb38e1b1cea619c75644d19bf638b470d85712a4a2294454885b10a652c49468e8c8973020426884b91b9513460408ec509a23b746fe44d181020364762805d013e3a1c70d860b0d2e1a2c15a82b32a423b643398edf0e6e1c5c5558ab515760a4419698f0897302047628e1b00ba3b746fe94311d9e3a1c38e982b1d4d12de2b88cb088371d9450042cb84a610bca8e40d981b2387a09ac6210eca27fa06cc0d901020b741688e1b0c1619e409a820c855300b4a054135859610843b1805d055250c409a8e0c8553386c154841b1bb6378410a95448837386c1548e0d32621f543e68519103222dc1b3c1612f0d0b2e7538e71057357ec70d4215884217c445288692fe622bc40d926104a623bc93f809704ea599c1b098df09f25a0437b90f482c310842f897f324c2094c477927f012e09d4b3386f306c2637c27c968121e903ce021990281b3387c706808100ba386c0b08e5901b204cc71c8e111c0a3744af2959881b302040798e0d02c2017470d860b1c7238442f882150c2a1c3406c824b286207c46d7421580ba39647028e1b114a22bc93093a32b323744a18946b1b5d058671c8d35026b04d47088e1b0be23894305805d0d2e1a2c38e940d0e7a229428c887902c2046c70284d1174638a20b0ce1b12a65dccb248e0509325c3209ace1b1c4a017409a8dd1025a3814708849d0e3a57641de8e14826b043c03e941b10e633c2079ce0d026a020434b868b1c3e017470d860b0cee16c407981610596092c099873d042a1c747124215842a106c15c8c5485970ad41598c21183e0cb419c8c2308360ae20b0c16104a638e20b0c10f05ba0b6c7438269183a4ec454480831bb903ce2d88e1b0102058407985f11d0d058615a82b30b022d9c3d282b902c20ce419f8b6282c30ad41598c3106a22d92079c5b10ec60ad415980f302c2310c6188b650f261e943cf87a9189a31246258c450de61a9c5e384bf2d15058607985b11c361d8c25c86f9106e12dc3b082cb06ce05846298793191520de3b1870d0f3e1e143cb861512f2315c62988a528ae2f1cb8793528ec303cc25c86f90ec24afc62a47618f26587c95f8c8c896f1d8c3d2878b0f46315c6288761096e235a37cc5b10ec620ec41f88cb11be2f1c3b08c530f3e1be23b0c7630f4a1e8c20d8c510a6629b237cc76318a62dc464487a914da12fc63c44b98ec60acc6198b630f261e943cf87a9188230f461f8c370df20d9c35084bf0642598c39140f380ba059c3b182b505660e0c0798c3106b612e461f86f5064220e44728847073a4adc61e878b0f46310461b85272d0d12e61ad87630f3a1e143cb8c37188230f417e839d108a12de47185272c0d03ce2d8805d02ce386c3b182f109720d6c1ce8849108a211c465883711c621f45e380f30e1a1e143cb8615131a322c45294572e1e581a079ce1b0ec6020416e82db05a20b7c7438421096e506453698e313222dcc71f80f32bb112de95f899116e63224aec87a3096e31ea25cc5b100ba059c04082dd05b60b4416f82b518422d945458c4b0ec23a1ca0c842109711d861c182b500ba059c2d88a8b18960bc470d860b0ec6153462287610f1631342939687264235c23b0c54d0d2e0b6c3d78761267e105412544b9856a25d425f84b92b652a2e17887630f0a1e5c6268c4925ca35c22c0c2b50566160419898fc8b030ad41598b63065a2d9220dc7a50f2e315215cc76305b60b4415a82b30f261e7c3d483af191a312c61f8c8918f60cdc5e38b73118e060c47196831795085615a82b3276e0ad41598333068a30c209ac0810cf2182c70d8ec71cce0b6c16882b50566346c1d890730c420e3c6198c4306723152040cdd72c4a2afcc2b8add05720adc15a80811cda3714761803b0846106c6dc408185a20b7456e82b9042a375c34d868b0102383409a8dc70836160454a41359bae2b7415c80811c1a19f416882dd042a0ad415981fb15162a3469f9073065a0ce4547879f1531020615b82b5010236cc6658e6681030b4416e821508361a2c34d858117160fb42b883c3184e02049ab80391b5636f409a95f89b5700ac94a940b1d292b766da8dd705722b7415a82b7085263a46fa4add9b562afc6fd869b0d2e1a2c7318eb91d5e0274335805d1d7a1604a1885711d661cd473d871915b937d6932926110e210f4c2b8e669b6b375c6fd82b91b6a182c70d8ec31d5e04d475b4db59bf62afc6da809b00ba3954757813524ca1f8440c93ff20e5))))) (q (q (q (ReplayFast.packedGroup 6 0x34a45a94ae9866e0ce45dd477b98ea30e46418aff15f1191e14d83750f263ab497993191572067c0c68eb332421d6c042875d07620bbc0d296790c8e1dec30f92dd25c234946798ae916522bac579cb0516612ba624b8d2092432fc45f5849715f51dee3bd892117ba070c5f6492183aa1b3c31a89211a6633ec5978cdd0c0e0aac05f8ae89243248467a8497163124860ea86cf0c6a0aac49080bf092e349c66d860715d30da4a5b492183aa1b3c31a8b2b162e24843038369268e22842848831018a2c9a3bdcb07188a125c624467f8066584a323c29b06ea1e4c75692f326322ae40cf818d1d6664843ad80850c921d749e284eb07620bbc0d281672cf21b543a0808107062bd43bd8b010c3e191c9dc93470aca6742323c75d1d6664843ad80850c424cfc0b38af50c8e4f14115861f0c420754324863509d6008c9a3824725aa14245b68ae90cfe2bca580c38305361d043c983751d5a59e497993191572059c0d2819f07620bbcc90875b0eba13ac0c68eb3278a2bd43bd808516012c163b8835120fd2bce5798b1e9603075431a93c5086a13ac1ba879307620bbc0b396791d5a1b5404092d727424e6c9c4850933a219f439d85b115d219fc5798b1b163a122c5914af386ca0ab436780bf059e1fdc0a880f1170e12345c4467f86ca0ab43678af3017e20c416787e711421fdc41d859302a219fc078832106722ebc5df848b17512bce1b282ad0d9e2c040628831059e1f9c45087f71076164c0a8867f01e20c8419c8af296032d0c5a28aed0d864b9c59e4ae983aa1b3c30388a1255202fc06281c316350216042862327411dee1b282ad0d9e08b4580877b15d22dc46178b0d03ae02fc9348fae95d316cc574833701e241fc82d90df04ee198440a881920f641cc9968879088610f43b8981a96032d8c5828c3d160230aa3bdc22d15fe41fc82d8277102e2c244358b7118f21dec07884bf1d192c2657c8b69161230b4580c1d711892bfe19b833916e64b745b54af9845a41fc82d877104ee2054996861920f6188430f8c7e95eb2be45e48bc5092e2bd257ccaf916022bfc5ed8c0f16be0d8c96e833718362c2cb4c4aff8d4e2bfc5ac8c0117ae0cdc96e836318120b04585d69d10392bfe57f8b5b25ba2d845ab982c95ff0cdc83f8771092e2bfc96e8b0296032f9c5ef8be116aa4b74cda8be895f3070c57c8be7092e2f7a578c75b0c921d749e284eb32422cb45788c131602125c6014af195e231d45858c8295e32c845788da1169a33a46948bb095e30d941568af119d62ee45a881d3066e03c47d780bf1c8249a2578ccd916922bc419b907f0a7e41ca66cccd9092e2eaa66cc8c503a6125c6724b2199b2344c5c68b211a53074c4624b2d965a34dc24b8d289d671c1c96592530eb64dfc2568021268e0214311824a9d5b0c141d84e8d8d5a0d44c224e878ba60fa273fd3232e6d079632a81e50cb539ee0908f989ce363fc1dc4e6d805e08ec03d4e6783c216b41e3802498e3108c638843e900f0d740e982f9100d398e2fc86610ca93956a5191c49c8f19b4c644cad8aee2a92654cca9195938fe29c97c7290138e6b448ba29c6b15bcbb54e2d8a664df2714cd931b2a1dcc6a34cd7a9fe19b466b4e25a66a59326cec5271b39384611c83aa9b3b4cd46b24cd79aea56ea3b0c4550ec1002e93085f1105a002c93f4cd59b3636743b98d4c99a71994afb47098d2a1a14384948299570b5c16981629953334c65587651951334e3b6876919a532b666b8cad0ee63352706c22d075537f601696e29beb1c9c39693b88c230fe43084de189361c54a8c4ddd805a55f26edc1f100562b726ebc6fd270d374620a808e9b97075c31e88b09b8f0d9499281510fee20f26e2c37302c536e61c7822f04e936d63a194450c8a0fe42c584fd08d660fa6d9c42331e536be124934a9b5700acae34d3f813a34d61048d1b84866172678c73b3266360a665c4ad3165330e2f89596914b08e4a9288a5115e49849d1927f00023592646c501049a1d0432d4c8b80960f9c0384c89848a53cc9444c7b8466416a5b3c41716cd315e227850909653156c48862e98a755ac628d5b511a531362ff84170821312e3c7875a98871bd419141fb83f6502a620c84f10a6236c43a851d304d30fe12995ea986f08d48234c338a8e65ca618c03b293e1f745db4c27885a094c3a18644984700b4a3894be984314cc9ee8438983f093460ec2472d592f2e2b394c297170f342b38b67848e52b25b2c66d29e117de2fb859495bb00eca894abb84a622944578519042a21a440d887911de09d43b79242956b14cc99b4a998e3a60aa547d40b2bf210f4ca081ed03ea21c4930809306d202fca1a4a8d847e4de2545c03b25152a2601e96bf00ad29b62fc85510aae264621a86632779263618886e892f30ecca83836f021125d61be948892a71ae4b6f48d783366382454d98525e218ba437c20929b520fe00981068c6f0fe428f961880db11c41fc83f70a4e01b444584fd0c6e2fbcacf83d280db21dc5f7404980da012402397b880db01b4037820324bd20de70a82b79c1a63ac15b8abe8ec3159c1e746f989aa118234dc4d308c116062f8842f10dd0ade70f96ed0d35088e11e97668427383415b82b50426090c11142138d363834c758abf1c2a5c146f582130b011a6e71c98571c19) (q (ReplayFast.packedGroup 6 0x19f433c863520fe09ac483838d076a27bc97085e10b8e17744fb897b13f227f45afd77f0c0d2d4e00b9515120e09ac1da907f071a2d4c4814b5980665c1a5a9c083045e266a58fcb1f120e0f0c89a841d081a101421e887124c259fc8f2915a963f09ac483907f076a0e344fd4a898c5a18bca2092fc920f2d4c836890707862a242d88b1f01360fb410881f312f92c7e5448b1f211e2d5e8088b558846652a544c3c3163e2d5c802804316aa40bc4838a890846102c1ff8405004210f4afc8871049a498442d939b2ad60f5c09f858b2a1e4b2c92988db0336041a5abcb2716a641b44838a89211e57ec019809b16ae55947c74b57920e026c5af8b5716b12d7e5a9906d07863e2c1f681f1042225f25acd08f0066241c04d8a8916aa2d4c83695651f212d5e8478033081a0ffc20286612cfe213c5c54a8996aa2d4c8368b1f211e241c20684050786479c80892132432026c7ba802d2ace07c490b866115112d565a9906d1bb610bc5a9906d163e241c59391e524c221c421e8f75013640425a9cb1f211e241c1ff809f0142404477d8b4b005a0f342b38b4d20524a34a96902c969b00b458b4b49aa6e52542da8d30963f2c9c84790a7163e10a40189612963f423c59390a71692043c20583ff08aa2c7cc8884e10a9242e25a4d3132c212d1620e994c920f423c483906d07fe005caa38b45169240a45a694aa968b2d245a2890720da66ac5a8c423006215ccb714b4d96962d125a4c90720da0ffc00b954716912d2e1e1900508161014cc78c4120452d262d8890720da37e47d54b4587862d142d883e912092d165a29011120e37e48364b0988161a145844b45920e242683683ff002e551a483d08f002e24249bd890692133eac4848b4387862cf61f5890492132cc44828909122a177448949099662423c59e83c507862d044848231090e596a59ec017003a593c4894b31920a2cbe1e183e8965b27fc4ec832d13d52cae931937896532814b3e8924964f0f0c84d4b25942e287c591c3c50786125c245892716822852590c6bd0afd241e10b8907163f11748584b1d890e12544944b1b9282277419f89fe963304fc9c84b1783f2658a06fc0bf02da037a58ac04b30f52c3e93093e4961b129cc724b0b8d1262e2584c4130d2a1caca414b07884a010c0a48093160b54cc9e54af382424eca05acaf3016a04740908fa09607628c84142eb85d6058a580d07f046a41b257fcccd19a21dac65f4453842e114a57ed9bb0215226e11c82cb04a6000494d4835a65a4e7c29c8715306651d2166c55b113620d416688b095f71bec35a87830e6d0a5e1868297264d2bd63b286f32c05067e0cf93b4842b0854bc34af3ae523e52578c331068633e2577cb0f0926125c65c49c385a60b5416882d905ae589a4e0c9c30ee62702576c785257502d605a98131cf63f8205ad7291f75011e02380b487f734141fd4aeb8b825082574c0bf06be209a55bd69d118d252e0c280a892771e74974492189ba4ac207ec0fd2a01237e58a873a91bb0c3414483ae904323744109698918b07540fe477b8d6e58da3aac1a50f522ae2392c0f11b8d1c0eb4d82c08dd703c4381464da4d25a62323c93b127a070c4a54623803e4e0a061c6cf0185143617a82c085df0c4437540c383ae63b2042c19f24d9014e14d83750f263ab4116838315720ec4b3c92f32632059c0d2819f031a0bbc75986470de21bec57486cf010a014c49080c319ea2e546228b291a5e0aac0ea83512d32416c40e98ed20e62adc13a40c38186125c57540c3892e2bcc58c40538d9e33ec5978c491a5a2fc45cd8d3b0556075405f86ad097e0d44b4c905b103a208c3e098ed0f7e1fcc46f827501be04ac392881500a664b2042c6470e0a0a6c1ba87931d5a4bcc98c8ab9033e063475983b105de0694b3c80c30a1a0214bcc450d8e0a1bec378816709d61d5408486790c16187c31184e50a1a2dc45da81c317211436326850d180e4c5c5a58703817e371a326c33f066e345a286d07f20e62bbc29c80f1181e2f9c60d86b11f5e2dbc39240c395d20a6c1ba879325e63ab41d882d50c8e1c1438186fb0de21a5498c8ab9033e063475982d7034a1934bcc877b09d63acc084816709ca2bc42868269118a2bb457a907f20b6030c57e87711605030e83980f11b8e438457780c32cd12bd619f833716492bbe83f90730a724372576caed09162bba462c8c5092e123c5d348c595ea231424b848f17fd2bd60ea81d7092e30b2578c51308220f0c23f464d8e0a0216327864d010a4e6a574c29b06ea1e4c1d882d50c8e1a4c382870315e24c6455c819f031a3acc0d2967915d2193c326808515ea1042574c29b06ea1e4c756967925e64c6455c81a5033e06341d88eb305aa191c34987050e062bc459686fb2f3213ac1348aff15d22bec83f98bd20e52bfe5f18b2118712bee574907f15f62d243b88b5295f7125c6018c7519ca34a45d54af5949a28d424b892e95e319246b685af078610c4208877b8c4619e2323c29b06ea1e4c75692f326322ae40cf818d1d660ec417781a502ce59e41c1875d32421d6c27593c50c9202143238b2d15e2159c30f92dd267e1dec57a8d911a262ee46098da9097e2ba43568af981e2611257acaf515f20cfc19c8b8c95f341fc83d87150ee2437460180f117552bd65dd8c1519da) (ReplayFast.packedGroup 6 0x25ea5eec61d015a0f1c1e18a410b5216b432482d505c229241d8876d13ed167e3bd8ba90b1e16c419780ad078e0f0c5ee81e917be16a42d6864b0c922f844da83ed0b3e16e452387651491167e17082d5015a008c00b801d14b2296c3b4876713fa28ec1db81a50b3d2f862068023078616c41e3858f17521dec5ee8bdf0b52192c30f822497bf0f0c52685b914823a1c5054bdd8ef62ea42c785b1065e02b45ee8a4d1722293c4c387650ee20c345288a35264e06944874bdd878e0f0c2d483c707864c04324898f13261d944ca477b8b620f1c1e1877b0b5a0b549754bd793261da44ca477b8b6222f45d4858f13a61dec31092c7134e06fc4c3477b8b62163c0568a4f0ef629443b48c7313f11dee2c78a4f175216c420683ff17ae27e43bd863100a6243a5ebc0ad078a0f0c3ba8a3518da5b0c4978a1b091228a45e4c50308f52ea62d8858f078e0f0c52585ad05aa2ea45e44bab834a244a373cbab14a5163e2c785b1081a0ffc3738bd697b716d44c54bd78b1e2f2652986dd01592efe36a86fb27712ee64fe85b313ed163e19785b1177208442c78bbf176a019c48685b312292ed65da8a08977f5a5c5dcc58f0b620f0c5dc458f8c3e162c2c785b1178a2e6c1e385850d8a2efc2db81bf13ad2efe05686dd131d2ec62db8a0e897712ec4a449c18786019c1f6458f865e16c4108858f25f6187430f858b015a10341ff8017080a2ec432f827d19522eec4e0808a97772e0c7ee822f1f992ec620680230c9e08925d3c917122a1dcc48149c180ce26d65078a110eca284a2c7c5b1065e19ea1a7c3c31d22163c754433d938226d2197c02317622efc5e48bb11776187430f83c3067a0f1c5d385a9015a2f145ed8b9517ae46541978bdd069e266c3b989ae869f0f1c1e2834f13d627fc1a0876d13b22f7c52e434f878e0f141a783490eca271c4ee8a0117bf1b149614bdd97ba26b25ebcb9b17ae16dc5ee4b95972a264a5eeca59069227f25edc02333892f5e1e1918f0b1e46625e4cbb1177618741e1833d078e2e9c2d48023179253725e2c3c717892f2605683c7050a2e445e2c6b70b092eee5d883c3067a0f1c5d385a9178a2eec1f48a0a978b008c8ca8bc5050e53725e2c0172aa63fc4122823b11f52efe14094dc977710341ff8bbb048a18c25ddc33d1762103401183c30c4208941408bb997720fa45044bb9878616d41f4897c976b16cc5074bb1867a0914b7b4baf94a6292c5d5c5b713152ea620683ff25f21ba435b86288d170b4434586e8974f0cf433283c307d228325c8cb91149d2e6e4d689a70b6e25ba587c40d00460f0c8d691b9263a2c3c4384b9592f61dcc4c74b91949a1dcc4fc4b8d93de283c3b98a109713295c529876d13f50cf633780ad081a102c202833d05b20b9436986d52cae3aa452b8a530e861dac3b68e9f147227ec9b7819107652e1e147891296e7262c5b4c1c313a92d8e52a8a530ee627ea544ca8914712c9e48b819b14792c7e20e9336951329543b88a52920f295c3b68a528f97273c3b789da867b63ac3378245067911a652b876914a90cf620683ff00460f1454440ada11e1f2c85f80ad00622da419e866f16c50cf60568031163e10341ff862d0ace53f40568b7316d2078c056cb690f962c7c19e840d07fe008c1e28e011c0640b45448b2708d20cf477d802d0f9640b44838b69163e19bc330902f015a404421388fb2dc607049e14b6988d20cf45b48efb20522c9c92e901096d300c45b48b63920e2c9c5808b632b2644fa5b9cb01188d2da65b98b6914192dce5b48df9078611a43e58b27078e2dcc33285a91416163c90c925d1f212dce90b925d1f1d2da61e1846907dd1f2e84787bb067a3fdc2bb833d1fee11a477d802d079a21643e5833d1fee2c9c2348efb005a241ca118fca88d30f0c234909a96c72c048368b1f120e2dcc83f4469a14e2da48478b1f083a11a4580899d11f6614c032891e88d31074847890716d200c4b0a805d081610141e18df92e0a16c41f48469141e2e1c72e914900862d8caf383cd22b6159c3329528970f10740188aa90a8221cc438933d10a2216c24383cd0b660f4a5b9c3b531f52dc65078b6f891628125b6c925092e283a234c017003a31b4234807096d7008c00b801d0042242a5a5c40b080a59f428d4b0782422c1a58fc22d214e0cf45b583c3163e108c802987920fd2c7e19e90a7045a2dac58f906d004610745b6954d087a21c45a5926124ca0934a6e928d20592db6853841d067a08b45b5907f30f23fda5b5c33d120e0f0c7e591352a9a44aa5b4c33d1f552c7e83f833d120e09ac1c683b50152240a19ec33d214d24264e3833913b90cf68478b1f20da005c19e89092aa52d8e48383c3226a102c202998f18824542484c09d16c60f0c84d97791e290cf658f906d12120274206802307860cf45b491b31ebe00f45b04b6996d22c7c8368909013a0cf483f840d00460894126823d18623e3a5b4cb1f20da242419e840d0046089414389aa867b2c7c121906c865f0cf41978333135d0cf64cd833d13fd265e4cb899b066a271a4cbc32f065a265a484cb1f12112d8e48383c3226a010c58f906d081a008c1218b61ae92089258fc907163e44ac5b095fb22b12d864838b1f078644d420e8023087a21c49308043183e2eda5a9c48f13e52c7e58f826b16a6))) (q (ReplayFast.packedGroup 6 0x66427086bf268608ac12683c32106435c82e4ba9852204d44c6873b002e4dec1254b3d8522005c00e83c3034a66e4b278b3c931b0a44116827d026a02b420683ff0046005c33c898d060e014c327824b011204b4a09498da1160ffc00b801d07860694cdc819d0112593c48b8717231e3f7483995951e911d56327822a86e3141c965427d84fa0dc42d6c291081a008c142c2850449167e1e383c317c50dc609a867d04fb244c09a83c30eaa2ae45d4827d01360dc213ec3c707861d5414782d50b5a04d45d48a4b2632253c010840b15720634083840d004666c44c6827d0b3e305a4c6cbdb0dce290c35b898c97530a3c33e4755826a1d5414d867c8eab10340118bcf026a0ffc00b93191356023c375d1971f9a45ac120915c8d6326ac2f4ca430c1e29522c7cda314850dc61f68a0c865f4c147cd41358b1e04d48444307860e0cbc51f876514790cbe3b5877114b90c1e52c8a5b0ece28ea177c95f1292278c375892a826b04d42be82ef0ba6187c3588371015a10341e38023078a2fc209ac2ef0cc20f1c1e1832f026a0b542d78371060e07a42f486b1081a0ffc31883b50102102c0118017078a00742028021048e2ea4115836f07620b5c16c8be72f8a11fc98c80530eaa06342728511020e481c96a894897cf0f0c1f54ba985de19841978135111b0b5470746b185de198409a832f081a008c31082d51c1e08921b8cbff02690bbe09a840d07fe0dc4314857d05de10341ff83710c5215f409a832f078a22345d486b125fa0b941d84ba98c162bb2584ca531262125450e488d826a0cbc16c82d127721ac60568a8908160ffc00b8021076a4c6c0d28191020e02245848579a5aa253a1b8c135065e0ffc00b837113560ed45dd841b811e06640454371826a0cbc206802306e20c445d44371865e04d416a830703d218941e38405078617942bc85af2afe0dc420d4579860e189409a832f06ea106e7568b69148504d609a86b113360c1c2bc89fb015a1034011822908361dee0e089f688370f1c1e285d10c3a15f44fe89ff2586106a2bcc6b117ce04d44cd858f045e465209acc2f18560c2c3bd86b1015a27fc4fe877113ea1a8418382ff0d9630544fb813516c6163c305821b18720dfc32789dd13f21d7c60482ad03aa156c28189590af227cc1b2888d018a20a23bdc6b1015a30ac4ff8c2f061604d45b18247065e1034011822b24a658bc48186610ef602a261cc3c70786192c9274c2b8d6230aa617c6b1060e271c61c8625185d30e635889c70d620c1c60a8c2f838627da60ac6b1015a0f1c30f8b630d6e2f5c2c24c1381e243624d2c9a5037e07044e84bf1985a26d25f3c32f20b92f5e4f78bd70bae2d8a48ec91d17af174c2e88b8c92ef25dc52e876f147925de3ba8769147d24765b185d71419241e3ba877714b11f065f38a590eee28f2358d06f065e02b41c7905c8bb3121c51243158ede262cafe8994860f2f5c183891d24e65394168831512e6304c4bb832d20dd0c1e48e8bd70bb22fc42c7860b015a10341ff83c7078a0f0c4838c152bfa49441bf862d0bca57d410d83070d621ddc51c85031456121c34d8a1c8d63291452689e913ae156c178832d0d621f0260ac0ad17e224744838c15185e263c2f08a0e985f1db44ca85e11425305620683ff0c5a30545294907923a2f5c056861d120e2f5c3128bf10afa10341e38023078a30b69618228923b24745f8897b13f617844f74c2b8c4227ea603c31524e51a6e35f869a97af24745f880ad17ae301c5b185e11719307e52d876914b1306e1c7918e97af24745f880ad172a262c2ee897c8bb324745f885d912f61034011822504562f5c310898a97af02b45eb925313161984b174c138da610341ff83c7080a1c04a0b988a8bb32fc420683c700461014c25822b18261b4c2ef85d9180e535c380988a98271034011822b044a24745f880ad182604d4929962f0cc227ea09ac9fd140204d44fd4c1397e210340118225015a304c60a8a5b14a61da43108a58982b1dcc3b68a5d0c42295a609c40d004608ac20292532c5e198432c85cf1419303e0568be70ee61da42678a5a981302b44ff89fd0eca1dc450084cf13e9301e20683ff0bbe17643144c0397ba45741cb911497bb0e3c1c89104974f029c5d3491d865e1034011891d061a2ea248ec32f123a2f72576ce1b1d29247648e8bf1065e02b41698311131e0ed4576898a980301ac1f54aed87fe005c330862115da25bc4ca8bbb0ed6022c0d28982923b2fc419780ad1326262c3308bff131e1d943b8899513060dd43af850313024cc4187848f12392ffe197831117b92fc62c7908897db121c4f84beb833624525f4c77113e92f9e3b9877514752256499877312451f062bc88950f820b025f0c9f117bf121c4f94bdd881a008c5d4d7ab0b3e0ec23bdc58f015a103401180210456494c965919532021c648e1459f86de08aa2c7c32f078e0f0c2d8858f17521dec2cf86210c3a2f845ee8bdf0b72282c980897c97c30f1c1e18a4d148a26b498081c1131d2f7e5d4859f0c42163c2d8832f078e0f0c5ee85b917be2f845f1c6490b512f861ff8017130e269c1088bbb00ce022a5efc0ad17c21db45ef8be3130e2f9ca87867a97cf0c34bd74be3878e0f0c2d682d585aa4a925f0c3c707862944980899497bf0f1c1e189f92602) (q (ReplayFast.packedGroup 6 0xffc01180170f82255c60f89eb011e022414986790c9e504a4f5c28d021e02b416287c112ae307c929828d021e02b416287c112ae307c0c18b63002e00744b584cf0cd2300c0c5818f2c9e2e9a4b5c96b0ee627a45f8896892d727ac5f8896a983f102c010810b06e2041a4abcc1f0ee61db452e44d39176139a162c28d021e04d4056840b0042255c4cd82b30d82241c0858bbf058a1db463a89ed14ae32e419796eb09a624dc24a8a2299730acc3608bbf021e0ffc00b808f01120a4c5f88c03031e25b2162c2b30d822efc0c18135015a28043b589f50e760b142698923092a27c263fc183015a0acc3608bbf14021dac4fa8021051a043c2058135120e042c1e283c3065e4bfcb7584d30a92248c4f8847b091227ca61ec1a11205305e35f83c508c1266e0c18c07138e0cac10b89f1092a121c491967d13e50cae056813503060a3470a810f07fe0f1c00b83c3182e28043b589fb13ea134c4f8906f069a0cdc4cd89dd04361c0496e89f7065630f4824811d1f36552c33c950f03864c0c4bd4c3d8042102c08383c50786062c0a9847f16390cae83790370656044c4ac90490a92052c8434c178df61b54087840b07fe00849dc86bf09c249548378107066e494c4ee4c07815a0f143b68b8717fe0a3408780ad08160ffc270906f07220d0c198904913b627142a492ca97e30cc46094bdd92ce03c44f34957851a060c4fe895717af275c4d7c34320dd255e146818313fa04d4483891d93d20cc483749078d824d0a146c28d06160a345eb890712ae060c09a80ad081a008c48e87730eda26bc5b18bdd187a29724d7c9af015924761468bd7120e255c09a80ad123a26be26c86c125be31d248ec0ad03062d8c5eb87c112ae1034011891503362fc460184dd850e0892146cbd7120e255c0c18135015a0f1c1e2891d0ace301c26e8b630f82422c26a86c9135e29644eb8c1f0c1e4b0c4d681c3172a1034011828c935f301c48e84dd12ae241c0568bd703062d8c09a8773135e2762146c28d18fd26be0e181c7132633344d744dd980e2f5c4838957015a136426e877794721ddc52944dd815a2f5c6038957120e136426e891d026a32e43bb89d70386071c60b89ad199b0a341258133180532e650b8a3b092a121c495967d144931d663a8a3f0eda28ea63ac7770ede296a60bc9830eee263a603cbd7120e255c09a80ad182e136435a8c7515f6301c99489830ede2652603cc07131532a652b876f147131d660b8957120e136448e8bd7026a02b43e5cafb03861f2a60bcc171422311452a4c17923a2f5c0568775182e2da463a8c798386273a63ac135211624743078957188a26745f88904982f305cb4b8c4512f924765eb890712ae04d4056891d078e136452497e714661ddc5224a49982a28cc3b78afb149124765eb80ad123a291c3b98a43148a31265048c45878617741f44bf183362c9a48ec0ad026a03ac0c1891c97af060c09a80ad078e2fc42c380eb0d7a2f5a5f8c90712ae060c4fb8c4518ea27fc26c84dd13ea27c4624897b25ee2fc2624c18313ee060c63a89ff12ae241c26c89f51892060c09a80ad0d820c2c39b89fd0df61dac5004c75826a422c4838957030602b4307899b18ea27f43b889f509aa27c463c897b0386271c1848c83892a248a63fc22b06fe193cacd4c7992ae060c09a924b120531d60c18c4518ea5a5c4bd4c75861631260e189c697e312444fe4907920e060c5f88bff13fd31160c189fa920f02b409a815d120d305e4c5846314192f261e283c31791241e5ff8c1712ae02b452c876d14ba060c5b1840d0046241c61ecc3d04491b163628586987b103401199210e0e08a2483c0ad03062d8c4838917164f020c14980a8920f241c5934bdd920e28f45b18c3d17ba066c48b4c3d872e0e4461e905a97bb44545ee8c3d8526245a60bcbff0616305c4ec8135182a30be52381c3132530ae35c8460982b0f1c60a4c1788c6284260ac6b70b0d2ffe09a873a92af255c09a8bff0e7625525ffc95717e304d416a80ac97c71c54842495783062504056840b004226345f189510eee1db44a48957129e134c36a92550df602044a2810712724ee492986c1127e24f419690d9092a050448d88f3034244525f1c1831282263409a80ad17c625243b78afb12ad2f8e0c18941131a4cac48d84d3128a102c1ff83c50786616416b847f175712244a3498d815a102c1ff83c512aa139c3b9895104fb1ae4232418384fa26345d581829753122451549b194a6295c3b28a54830726344d88183081610145f18ba90a2e09f451c896714ae13d48434be384fa26c409a80ad15121cec26e8bdb9472294c2488a1c9753263409a8afb06220ffc4d88199015a102cac184df02ba245a4d8c13508160ffc1e289b10e7613845c3c6bf08c926c613e80ad15120c2c4a78a552cc227524c6c40d00462634112827d076a0a0c489498d876a09f45c348fb8046509a16ad0850e2a422a142c3ff002e0224147808e84fb09f42d683b484fb09f409a82d50622171414282912cf25eaca878678850b1034011828505aa008c188840d2f56089216ac98d081a008c142898d083604d405682d51752383c32786eb11f626b44d881a50ed6268a5d4c98d167b1034b6b441b87fe005c20d498d852204d413e898d0e762cf41168383081a102c1ff80231752) (ReplayFast.packedGroup 6 0x1b4422282ad06b62de2189c3710626290a1b8c0ad0d6e5b7c1908469143a24c45e48ba884db039c06480ad04da17442ad870f06e211a46228a1286e3103420283c317920dc4267812b0de2180c39a92d106421962301c405165e31142e586028e6b18d4506897d1406282450289df0c921aac22282ad170a282a387c463142604ac34293291419174605687750e1d0c562e8831484db039c06480ad0eea09b4387c32f2d2e1c3c18ac315064228ca387c0ad065e17462ee8a06862b260c45e8c7884db039c06483152d2e09b21afca191376258452089d1125a0d7436781d705560bc4aff80bf24d109b607380c9062a09b41908c4506be26140df94e513a1156e1e286b905022634230435f838225f2190c5d117890c5606480ad078e0f1423489bf12ce2f241ae8a2b0da20c4c52192fb0d6e262cb6f92c305f2074c137893113ce05b4156833315d21fa2189ca0d08c6262ca728b6884db039c0648c451286039c0648c4504da2674593890485030f1426a8c2a84db039c0648c45033624120e8c3c70786282c981897c83071fdc40740c9815a1dcc1c1895116c61f044ab80c913d21c1cc908183135a2fac59389148307103401196aa8193032405683830ee61bd41998183112a074417c82f1172a4da44eb41d1815a0c543e082ad0706255c189896906be0744b478503145a0314190883b05021f9a0e8c3150f82065c156896906be0e0c5b183c707860cf448a8b27135a09b4ce9883b1072211c1cc855b03a2075c2d78b908ab705143f343158f82065c4b4835f12ae0e0c5b186350c92193c5c8833d03ae245459389ad04da674c405825883070ab41c180ad0ee61f044ab8313019225a41af8b6305f602fc0c187e7050219243278b9103ae0cf2140c1d1015a2d8c1e383c30b5e2e440eb81d5067a2e541bf828104d10c4e0568b63078e0f0c36786d1172228b432485af0a060b843af4183815a1dcc064896906660d7c41d92be819302b44ab87c107062d8c3b983c30702061460783710a0e67646b6864f13d228b45c88d8d067a4914156833303ae060c05687c112ae141c1c080c902c5060e49982fb01821f9c41d92c082570e04b5a40e7862a156c0568773042e039c0c189d681cf02b43e0895707062d8c1a58773078e0f141e182ab05e25a6440e812b112a033451684650da21a143619921148a0cf41ae81c3172a4c0c1898b9101ce075c413412b86960bc4b4c881f108e208c3f980ad042e12d422a895707062d8c09a83c502e204ac232868532420cf41ae839904da596a2adc10f015a0d2c3b9840b07fe139c50f84c120e9134e118954c862b043c483821707860c541f480ad0eea281c5018a1318da2f24492832b8912281218ac10f120e085c1a58315098228742ee8a02862b043c4839074858b553484e428d8d8e119a0c1c10f08160ffc1e284d281cf02ec06280e7031625a20aec217143d04d60568135051a043c162815d062a241c845818317c629720c1c0ad062a060c146832b0ed2156a0c1c28d021e0b1418a8907030604d405682d513fd0c56195815d058a1b4c146810f030604d4056840d08160ffc01186b517fe1c3c270873512a64d7c70a93b90e02247497b822b12d629243e5831492d7248c24689f2923b32a44fd470f8e1e0b1435a828d021e04d420580210e6e1c04085906f206e044c824470f97fe0b1435a86d3051a043c20583ff002e0084387985901120b449dc870102161d568379037022e3e6a39ac32b051a060c4fa89af139d1c3e5ff828d021e102c1ff8021078615240c78107210241bc81b9083210e045cbd88f9b2a2e3c120aec1830e6a1c3c4ff82c5051a043c09a80ad120e057239ac2c5051a043c09a840b07fe1ad437d8bbf0e6a0b44c2c470f8e1e0a3408782c5120e04d43aa908a920f102c1ff83c504fa139a3aac28d0696466a387c28d0656156e4d789d8865f29543ba8a3886575394162c28d015a241c195832f0ab60b143e089e906620084087840b02160f0c4b5918f0902141c516847120ed156e197832b0ab6301c15986c1177d156e19780ad0ee60cac3aa818307862d8c2cf8b910ab616cc5238e871719156e3aa9088865f0cac010828d021e102c483810b0eaa060c09a80ad078e0f0c4fe89dd0d960ab41978b6313fe2c6c845859f0d421c3c3b88b9113ea2e9c4ac8c090702676428386350c9e27cc3ae833d0d0a075c2bf89f71772156c45891ad2396226423a8888865f060c4fe832b1c2a2efc360899a86570084146810f0816241c0858755030624744fd8bd7065e060c48e8be9138e27f40568a010eca0cac4ff4be98eaa02b40c1891d13f62f5c4fe8a010eca31fc4ff4bd7851a043c09a83ff002e023c96d8088923b02b414689070eaa24743b689ed06621b748ca491d851a2474483c28d026a02b45f48c0312ae241c6038bd6980702b40c18be9026a27f4500876513fe241c4e3832b0e752fc663a941097d3060c05683c7078a4b0c5f88c030f8227f45f489fe98070a34087813508160ffc35f84e10e752fc6146810f13d7307c9294755851a043c0c180ad058a27ac4fe89ff0eca1dc450089f5183e494c146810f030627ac05682c513fe27f43b889f50eca280460f813516c6422c38b840d00462e9c4ac875518112e9e60989dc93d704d40568183058a2d8c146810f081a)))) (q (q (ReplayFast.packedGroup 6 0x1f92146d81931b5017e214995680b7016c02f4289880255c213cc4032ab5074e2099944832304549f0415d8a8e4c42095c02f2d7103261df957a80a70324056812b02ba2a24029829b0321014e0648053076906460118017003a008448a87711215057606480530322074c187855502ba0a4499399c106e62d2a0aec1910192014c0e9830f02ba0f0c19283e907d60194743827d12320dd499386690eb61a1416389a511ed074e0c880c900a609f413c81d3076909e60ae81910192014c1da8297002e00741e1829b1801074e14d8918832305741e183eb032224c40ae8065122506460c8827d14ae2f24bb641c7891e24c20c8c12b14a5062e2068023030b0a3c112415d941a04ac0648053015a057414b89b482bb09f45098185002e0074064805302ba0c3c03880ab120906162d680c882570324029827d062204ac6228a1302bb4c9c14d890482570324188805304fa0ecc1ba8a5681e326944c28973038e25ba073c1d303aa26f2064c0e7015a030402989fd0ee227d42aa80c1015a27f43b889f50192271c17b82ab04fa2804281850713e6256409589dd0dea0ce4078412b818a03044fe86cb015a2d8c13e8a01078e0f1438392c32ab2648431a8649067a2e441b481d710522274b06848713ee1b0c4f840f1818209f450080ad13fa1dc44fa850313e6141c078986317d903c6060895913fa03244e382f70d5a156c4a040c9818253944fe80c913e611a45f640c9878a0f1c13e80c1140204ac96194e513fa02b43b889f5019225041e1850333b2491c4ac80f102d2248a095c0c100a653944fe80ad0ee227d4064840b07fe1b1c27385568193030413e8a01017627c44fe8bc917bd02ee1e284d50519014e0608053017604ac4fa89fb01920c5c4f785dd25d503264fd89230192124c4f840c9819227ba095c0bb0182014c136827d14022f244f98c3d13e2122449140bb80a6102c1ff80bb04da0674273819d0042005c1ff81a50112102c0c881070a3a4b5414240bb80a609f420583c5080a0f0c05d82e305b60dd41b9836f099e28fc4f6896d0a2e1aec24189db14620ce4cac40bb8176014c18883b0824f424c1628fa0817709f42d68a570742014c18880bb0dfe312a05dc40d11f609e46d3827d0b5a295c029840b0046005c00e840500420f0c92992cb2ab2055c94b9427020e0a3c144819500d628342e583ec80a702b402980bb024e05743b8827d06e22daa093c29b034a2a2205dc053015a05743b886cb04fa03041e38b63140227d40c5892306020bbc4ee82ad024e30240c283810a0e04ac31a864f0c9219a43328c1f02ca1a1419e8b910afe02ec1b181d713ee20a444e960c824f03040ae80ad0ee227d40c58923024e0bbe13e80c114024b2c2818b52831702b40ae8771018227d413e8a0102ce062c0cb8c1f24a603c2029c0ad02ba1dc413e80c100a628044fa82ef2596140c4f9848f187a248a177c0ad02ba1dc4060805313ea0bbc0c7890285df030402980ad02ba1dc44fa812782ce03c40cd890281e303044ac89dd0dea250458d832301e220f43f98127096a130410b89f080a702b40ae877102ce09f42058023002e00740108285021e0dc41838a8912160dd4029818d010a268c4af810712560d4c92989e3055a1bd41b28c4305de20ec27583dd2f3235b43278a3503ae26e21b8c0ad0ee20a140878167081600840c881a50346041c47a891911e20dc4929890086e302fc1ba8913055a1bd419f836506461c9441d84eb07ba5e646b6864f121e075c47e4285850a06740d288f2850b008c00b801d004225240cc890a82bb09f406089fd14b60dd40ae8305076203044fe80ad076e180c544415d818227f44eb86ad02ba0dc44a8828506a20edc4a889d704fa296c06089fd02ce02b454481910346307c4b4893324a64b5417a89e9096a2be21b8c1991229057606089fd04fa296c1ba815d27de24ca0aec0c113fa180c51d840b07fe24540cc84e50926057213ec0c1015a1d0413e830713620dc43b289fd0ba2180e0d289148ba302b43b283b70769156e3818322876f0a6c48a437184fa29641b883b714420c24222c49512690ede13e80c113fe02b43a089b1076e0a6c48b43b78e8202b413e89b1010203044ff83710d8e133c1838305088a0eda267c40d08160b941b799d688d30f1445d4445834a245a1b8c27d015a1d044d88371088a17844da4445815a09f43a0844486e309f4056874106e2111659789b486e3264c4ec83710386291a1b8c27d015a1d044d885d313690c560d283b684fb5394056827d062a039cbbd8a0d08c60cbe4ea8a430386262a18aca550ece28e213ec3211892039c377827c862709b4501427d81ce31cc2ef897d29ca070c4e440e7818227ec62289ee818302b406087410ed2255c2348c45142103060608a5d015a039c3e0838314b209f45238b8d179228bc5b183c50786121c1f48a210bc222ec5ca81c313b109f6056838301ce2e3407380ad07062d8c1e18e8681cf03040738a110bae2cba073c0c101ce2952136c3c504f9039e06080e70bba2842073c0c1117a28442318c2f13b103262ee96c2818302b43ba80e7019209b40608977065e648434293290629030613680e70192156c1b88313188a30e45098bc932421a1437887072dbe4ca44be8a031412249450289df14160be40ea86ab0182) (q (ReplayFast.packedGroup 6 0x1bec20583ff078a1cf423284e08e6f1a2c57d868b057202ec1b98777120a019c37d8373081a0f1c01183c30e6e1cec35f86bd0bca092c9288083045627aca704777815a02ec1b9828f12121dda485caf113f524261b9827b081a008c1e183eb0142155c26c8907983e504a345c0bb06e60f0c345806707d524165f380ba92070dcc480c3c311ff01941f5468b857210341e38023078a1a2c2be862518591a2e36a86fb0e4203c4310832e8b1f21b43be42b986e6103401182b90f0a57f411283138c424b6a15cc0bb06e60f0c1f6806513821a2c15c87e50626163c48088ff2175240618986d50df61c849dc868b0b1e03c41b9872d0e6602b44808647215641e441281211f4a026c829490186e6020c46b813d03321dda47fc5771432291424a892c8573005c00e802107860b7404082b71cce2ebc15c8ec28d171ad43c1868b177d23f613d822a91e727fc4e38351128123ae3d4850691c7268448f8489133d0c9616d832491bb102c1e2840507865f32448cbe113f90c3618699d511b921f612988478062542241cc043047253ea3f4c7770f6602b23b5c76b12be13c44ae476b89ea13ec5124511881610142678510862b0dcc18a80c08e430f1c1e288f28e3f494411246f984fe089236dc40d004657f411245dfaade4a9cb9c4483adfe19b4cbc43138d7a2efa17dc081090502ee5068081062602ec0ba82fb09071e2c3f480c085f702ec066c0cd140d05d64f78a07142605d4066ca0f16da281c1e18491140603345b742e396da281a0bac76f015a1e5c5088175068a0c2c4e441758ede02b43cb8a1105c623ac42588e510fa1bcc92b8a0305f635cc0b3816f02ea256cabb892485f70be417d897d124a177cb3b42e3ad0e0b8c27584f112b6120c50245b7978e2344425832d11220ec683d95fb20e50c4e05d83730626062c1d883750f120214506808110722efa1d8c3130176281c5098a0d0f3e02b43b59693141d062e0c58372830b0a0c0c2418b8506062a189ca1100a60c4c3c98a0c8317062c1b943139422014c05d8a07099e2dc43d28a0c8177283405d897d03a21b6c50783130ec61ea43ce879113de284450986f30b6e17540edc32b0762076c4db4313817625f436d8a0f010202b40298a11062627bc3b68a13177e1afc47e46db8f465a5a195c0530ec61a841e383c511ca21f41958a030d86118495584b50c161c7a0edc3610de6014c3b18373078a0f0cb4381db0e8916de1b086f305fa014c3b186db06e60f141e18a09176a16cc463889711c6372cb438745136e076e275863508f6076c50284fb12b50c4e3ce8373053223fa05dc3730626283c05d826b0b6e1be4508879d015a1c8447f89ee8e431db41378a132bfa26da37cc313141e28241e283c300a61d8c3d487912d4a27bc50988c704de225c47189b72d0e30e42758a0b08f65e7c94245b79202284402986a10ec61ea43c889ef142609bc13886f306c226dc4ce8c390c3e282c36285b713925a8c1a285fb118e5d9447185f10e8902ee1898a0f05fe008c00b801d004202ec4808a1100a61ea43c889ef14261c84cde88fd078a1b0c37c472186c21bcc02987630d420f1c1a5839b1092211c465887d0dc22bd439085b11406182c955490186e602043ce86bd015a2efc509876d13de0a6c47fc1a5076902ee1898a0f141223fc05d869b142102ee17f8023002e007401080530ec61ea43c896a513de284c46881c306c2212c4e4839b01760d2ccde48ff8626283c47eca030657121c24a8b2886270f141e187a30626014c508932b24e6249416b847f065523ee4a8834313ad23de30e85d30afd23d635a8bbf05a259ea479c2b30d821a7a478c341133122562678c17076d20f61e3861d0b0d1dde3bb89fa907708dc82a45d9862e2c94b3e84910bb120e635f86b5062d16ce35185b30dc120a696a894490170b6417283ae8fd31ad45df469b878a1a6a3f2c6bf177d1f2e0f483c701e21af42c3861d13aa06fc4d547c1878e0f0c36585a88eeb295c31e8a4a8ee329142db8a408ecf0f0c2e383e88e070f0c33683e886e70dcc00b801d168601bc48983c31d0e1c0c1b98017003a2d0c035890d03860c2447f47658eca673484547658ae615dc8c5475b931e16cc4c2473594a6121c5154725a66209f2387c40d07fe4b14314470386e623da0d1c1a324d91bfe018953a8ddf29544ea834513f50cf619e899286c70d8c59646cb881a005c00e840500420f0c0f28e670ca91b161e386c486c70d8c48440cba0f608bc06546bb8da61b543d646ab838e28aa2e8c5d114a5180e522892d091e289a2e8ca4b0b66290a1b9c373122516b6507848f14090c5e5928317092a124c51d431792560c5c49943b78b5a24a41db89268b5b16b41db848d142d16b651284931429141e3d287930a07133c1eec50307ba289424b8a2c8a0724ac499848b1251133e20583c5080a0f0c23d847f01aa145a241c3c50786035424143dd891e123451d43b789121214495437386e62cc21d9cbb514150ec631e960e86e717844824371a2c615dc8bd40c18182014c4ff427d80a609f452e436582924c521b1c3450666271219ec973068a25ea192c375099d0c5e2488b22861f1acc1604307861e6702180c29b30e50bbe01883cc85c71d9ccdf41db84fe076a162c2b71cbd014e3868052855b0054a6742978562) (ReplayFast.packedGroup 6 0xdcc2058021013606640c6810725aa20a4142849312350c4e1e283c30bb22c9418b8a3b090a2d0451642b9878e2c8214ac9f90662279213fc5d70175037e12580f0815b0dcc05d82b901be0a5413f80ad17e2247497b85dd064222f418980f084ff037c15c80bb06e62f9c032827f0e62225214cc3c70bae15fa13fc0df05720a5413f87e9056e0a64206802304520dcc206802311fa1dda15bc2b50e02138213fc0bb05320dcc2068023056e09fc1918083025a6242174c7710b7216d452640fd8d7a03f215bc0bb01be0dcc032879705d10a5615b829906e6066405d8067052a02aa15bc3730532066415b826b076a1e6c06f82b9017602ac1b980650a050ade14c837303320adc0c583b5101637d405480830835118e7928f7b1be23cd220dc7e525de03c21bbc11320790c8e1b983c307da19cc05542eb8e5e119214cc0df078a0a645c394e085d30ae4281429981760dcc1e188ff01be0ae444a427f86e60f0c1f68673014d037e06f86c1059104161b985e1138103f61e388f681bf02ec1e183eb01be13641b9819b01760ae420583c7080a00841e1806707d2305c2ab85510f3a1e6409b80fd021a4dbc46e82b51bea0b9c3f285e50b5e0ba450e40fd81760dcc03380df09b2066c2ab88d70f42043c28e870d078e03f4478907300ba03c42b386bd0b0e220c7408df481bf02ec48183c30836041413f8701330e251449e894112361acc48482f10a1a208c3df8be700a2037c24489390902251a13fc10504fe0ffc00b8377053202b439492d5011e090c819905b0236418a14cc3770176661c08287010de21a1420d851d05720f0c23182eb188a16dc191829932ee417a14cc37305260a6441e80f085d7661c175446386e61034202906108c60a4c145827b1712196c59785d7214a172c3ba89711376070c4d9446391e241ca1bbc0bb330e041438086f104fe106c15c837308c6156c05682eb188a16dc191857906ee0e5c0c7904c8ab71ca4cdb909c88c702eccc381050e02106c15c82eb0176661c08287010de2106c28e82b906e60f0c3ce8c45015a16dc1918377031e15e41cb997720950c8e23189fd138e277449186a5066e0c8cb4d850c88c7243491e84630eda125449b446393ae27a4359855a86ef25a44ac876d12d90bae52b89d513f6242c4988a1d0d6605c496687631712118c59785d7065d041613f837305d6041404083771c3e381402e818f17b90dde040894e820b02ec1e183eb08360ae42708105015a2e2405d837300ce0ddc310861d01e10dde27081050b7e0ae420d80ad01762e241e18e8706ed16de5118a1f0eda27c21bbc0bb06e6019c15c80ad17121c34078822d06ee0a4c487437781760dcc03282b9015a2e24206840504d619f433c85c70cbe093446f8377072e27c42bccc8313f90dde1e1904b2bd64132082c4e105d6106c15c840d080a1d8c3ce81052cae1b2c9dc8df50b621afc39785b705d3103420283c3254260ba082c2eb01760f0c1bb82e705d20b849dc872f07d61e7413f82b9004215e408288dd0aa115e61b9809b0af10dde1e383c30b5e13841bb86bd27721a3c36c856709c20bac13f841b0a3a191c1168625112224348398e89114e41ea323c40d00465c2a1bbc79d09ba02ea175c27f057202ec20683c7080a0f0c15a84e105d602b43ce83770cb6500c17282e1277216bc35e84dd86e60f0c1f483eb00ce1792175c2b509c2106c15c8373081a008c5c482eb05261372175c2b9056a138420d8b890ec609fc05d82eb06ee2cf2175c3730436188438f427f88360ae405d837308160084b86810b020e1c041bc818f09c209fc10d86470db6091c34582eb015a2e2438fc3130cf2171ca8742eb86e6063c397854705d64ee2345c02101760dcc2058107031e0ae420d970d02161c0413f864709c202ac032893b07861204bb7464789c20dcc1ff801707860a4c14582452a962e243f280ad129e02d439793b92b7a0fa213fc40b2e1a0084085870106e6041c0c7840d07fe008c00b808f0d161c7c39a93b90d7a1cbc11280b504fe191a39ac37308160084083818f0d161c7c3ce83ff002e023cb86810b0e02138405d86d7014a019c5d78df91ba91c7e1ff8017011e1b6e05483728d17106c15c80ad08165c34010810b0e0213845c48373020e063c1ff8017011e0dcc2068023044a0a1c05444e18da61ad49dc441b86e6103401181a50f422ae4112828307690ae615c87870d161bec2df8bc90db6287457d873485731b6c270868b05721bec05d837307fe005c38f80670bc6106c13580a7011e24845ed441b802e138436a86fb0e4202ec38f837300ce0ffc47a905b014e02accb2808f025a106cabc88f091eb0dcc20680230df123c64cb89dd11e2271238fc8f509c21a2c3f286db057210341e3802307861c7c2f247e5878e5f9a36dc4e10db51cde14d931889c31a2c1b9840d08160ffc011873701021e14afe82930fca1ddc39d890709c1244e4e3897304de26ca487d82b20d11dde92483728e6f1a2c15c85b106e6102c20283c30eee020c39b80a71bf23e9c7cf8f9d251a3104cc78fa28e6f0dcc3bb868b0df6248439b87830f0e243c05d47778e6e1e0c3c380bb06e60f0c3bb86bf07d6243e0328316921b242449e8331138924261a1832d127d23ee47d89fc8b6f272c50f89e10b6e27c23bbc7870d16))) (q (ReplayFast.packedGroup 6 0x10341ff81d10c5e262c2ed8ea11d4637d20edc053026a39d473b8df483a3033402987030269037e11680cd00a604d406f870302eb16c4b7b40df8b6203aa066ca0d00a604d413f80cd0f4a05d2066ca0d078e0f0c0fe930301be16c41d980cd0c3a0ae2066c1fd141a07a406f85b1078e0f0c98183b3141e09fc50981d100a604d43b18a110de603343d481db13dd07f60fe80df0b62283402981350ec60f0c4be8a0f176216e45058a091872167ca1089b7142618d4331836b05722844379832b2c0107f65068053026a1e9417d81758f4605d20e3c0532105039e08e824100f9037e0e3832303fa037c02983c5078611ec073827d078a0f0c23d8a05141a014c09a86730cce213421e887104da11c48b040e781be283402981350a82281c3ce87a30f22039a136c053141a04d4336908b0ec60eec136879d0f461e443d48a11141e284c4f786a109ee0d841c69649167507f60e3805303f90c8e0e380df02ce014c25a8325236e14941914325896a059c29d83238aa2281a18bc373081a102c011802101524994ab5824d027e5582188c26f13f90be62f88abb0c25039e3d48053026a1d8c073427f941a014c13f8134838f28340298135038e09fe3c587910199071e2758a0d00a604d43b185110f3a1e8c3d480e79426284450789ef0d42039a06fc0df038e014c09a854b141a0dcc20583c5080a0f0c13f851085c7107446d90ce84ff1e2c1718b4118d107f68db83c5078611ec0fe427daf3e46b20fec05307865e7c8d341c781be2834029813506e6071c23581fd0f4606842d6892483fb07f40e3426d8a4e281a0fec46b141a014c09a8a0716e21e9417d8174838f0f0c1e2979c8347014c09a86730cd647520c5c053026a45a4333916c81bf014c89280df027e014c1e1911d03165614438418b80a60f0c88e8a0d026a199c8948427087a447a06fc053141a04d4336908b0cce44a42f8911f0ce6441402983c3223a109c20583bb080a010c129927f289e1f6c9308741106621c421f851d09da145c89140c18eea26fa05dc053026a0f1435f84670e524ee2056c1c714a5023e4108722810b1484cbb4053811e02ec04280ad00a6030406f86e3078a068a06ac74d08fe0b7c9dc40bb817607f405680530182147406a83ff081a062c0478629078a0f0c22e826d08f6151c8f692033346609a136c08f145507f605d845501aa021405680530182037c37183ff081a062c04786290d76102c1e283c30f62137c22e8ecb27721d3423d8a2a8177023c05d8903091224c206ac90501aa0dcc03280ba81ab062c04780ad0d620f141e1808500a6030406f81fd08fe103420586e30d760b7c9dc847b0e9a1c2c20280bb0b96086c06a939108c20c2c2bb89f706be291a0fec08f126202b404280530182037c37183c5145612240d1c4651439049e20e98272b3e0f5a06fc08f015a014c06081a30f59023e042808f0bba02ea047c3c301760fa41b980bb020a062c05680530182102c1ff83c5078619cc336808f01be07f4481847b024e02a42a884e70106238c136860304fa07044bf427d963a122451641278176240c056805301820dcc0cd854d024e09b64938933090e24a2093c12717562512093c0ad064a02ec1e183eb0316180c1b9809b024e287c2478a14824f6094260860f024d07f60478312830b00b4ca040df811e0c4c275808f015a014c06086730cce16c428e87910a8e037c22e818b015a014c0608763144227c450c8a1f14461aa4073c2fd0dc22384b4340dfa13a0f0c221887124c2424c85791e520c5023e10b80bb07860dcc1f58051120602b402980c10ce619b42e385b1020a062c1e280df0f5e153426a8547015211ec301826d07fe005c04786c7030a02b402980c10ec6086c13e833d11f623ccb5282f901ce233c40481fd0386244a0c2c18504fb0ec482d40df86e602b402980c10cda19cc082840d08160ffc01183c50f22139423286850d8e037c0548b2702625c2a06fc18b0266037a0c5c0850316174c05d418b810a062c13f81a3815a014c06080bb0f6a294c4818bc90d55062e04280ad00a6030413f87ac830b014c0568362810b0f0c1f480ba80a702140c58053017606144818506810b02b40c2808508160ffc0d184e5042d068e1ff840d015a021413e86c30c5206140c5805303461eac1ba837300460c445e7837303320dcc1e1819f064611341ee431186e60a3c924427d810a09b61e28464834709b4042418b815a062c52c8a55015a0c441b9829b0f4a1c920c5c0ad030a28f41e283c3034628bc5a0818a83470614056848b1479062e24b8934830b02142348085017606141e1837307d6019c1e284650d860cba0c2c373034a0a6cbd04085815a09f41ba8085031606143ca81a31792014c5178a59091e24d20c2c085030a0c5a18ac74d25f9061605d8c5b06e5021613e80ad06e6103401181850f1e014c510831106ea0dcc18a808506610c961928a58875f0ebc5108955097a28f21d7d71509762512198c935092628f2190c373081a0ffc14d828f0c5d09f619080ad0176240c13e87a90f4e2c22192c44514410c8605d8373120202b420583ff09be0c8418b432385ae4f4a190c0ad04fa0f0c5f3828506421b8c1f44321815a09f45f387a506e6019c185832106220c941d74321815a0dcc20683ff051e18bc60a80f0850b) (q (ReplayFast.packedGroup 6 0x4d41e280ad034619b412040ad804603640668053026a10341ff83c7078602b431481050cc619b42d4908905d2261a056c0230642014c82e80d9019a03f405685c102ea293207ec0d9019a014c1e183ed1e0a176c2e081f1130d02b60299089019a04d41b98067015a1ea43e08bae815b008c06c80cd00a604d420583ff07861eac26f8663050a42148418aeb209214ec51a4023819a02b43b38053015a0dcc06c83c30046269c14980fd22c2458c20e843d10e2216cb1a40fd81b203f452780ad019a014c1b9813508160ffc1e1816d0f5228d40b9894d09ca12fc8d491b528ee3d5c032850682e7014c09a87a906e6008c4d380cd01060c04283416d81b2293407e8a4f0d420dcc0568023134e0a4c0668105130e014c09a876313f209bc4de816d0436193c4f2867706660d6c2d88ab72d4505b606c89f9149e29340668105130e0bfc02981350ec60f0c52887af06c2240c497816d02e20d2c1ce88491d0e232cb528a4082db0334481892f06e6269c149805307862534041819b1296258c0b6911f223a32647de40fd86e602b406c8023134e0a4c52680cd020a261c17f8053026a1d8c07e87850f3e1e745208a51146a5a94468884b02e61ddc4a6417393f20d8402981350ec605cc6b8839f052a09bc10d89bc8047014c8458373081a008c116827082eb24bc24a8a1a815b03341e183eb015a03341b9806701b20f0c1f48a4b0b820cba056c1c7019a0f0c1f580ad00a60f0c84040ad883a03341b9806501b205d428e843b10e2216c05683d282eb0f1445d831281bf0f0c02991af026a0dcc206809b013a449c8b5854100860bccb3491cd00be476206cc053026a03640ba80df0cda06fa06fc0d902ea09f406f8053026a0dcc1ff83c5078638548448e17210237d40e480831f3662d40fe851d163e420a0fec3ff081a18a42be837300a604d420583c50f6a066471e98e081b3014c06c908a82eb07f406f858b019a05d4082861f173505d62d880cd06e605d4373828b04ff019c108427d81b2037c2c58053026a068c845866d210609f41e18053210210741ff81351c2a385c6fa83c53306102c2739085075e147412398b5266e3e6a13ec0cd078a119436184dc848311940e8c40d07fe1afc361862883470f0c1f480cc81b303341e180d91d0e068a0dfc0532111068e06c860b01be014c09a8763078e294c4d586c513aa0bdc0d186e7178e232440f87e50b0e1b0c50e830f14aa27541b986ef06a20a3c924894e834703342ed80ea83170dcc20583ff09be638206cc1bf019a0f0c1f58053026a074433382d903fa037c1e181a320b6458413e818b04820364438871d24c2216c8b2827f220a0c5cc5290cc84ff014c1e19161019a0dcc03281350a9a2a841ee41a3819a0dcc03281d100a604d433381a301be0f0c9d4827f0be20bec1298325067a190c3a087af065627fc06c838d223e0cc404d935b1fd50cf602983c3117222dc3f188792bda47948d3432b8e3a0f0c066837327520194029832b071a0d2c19882411fca21c4930833d23ca447219ec053026a0dcc04d854d1fd90cc60298135236a153488f432b80a60f0c4fe892321ae09d424791a7324a204a192c053026a0744333827f01be1d8c739907304820c8e06c831190f221c440c88b702c10bee02988eb026909fe066837300ca074402981350cce04148de824110e2498417d88eb04fd0bee1e1805324ca46c20e8c2d9019a04140fe860b01be162c02983c3235a45a40e891b90cee4ea431a843d04fe57a216cc37303fa014c17d8293161d068e0fe80df0e1a0b6413581bf04fa03640d142fb81be162c029813506e619cc4d5828b0bc90b660fe858b00a604d4206840505b20bec73a91952332199c32a874f0f0e2efc83b8a390e5e41cc290919085f70b6438681fd01be162c0668053026a1d8c1e182fb037e04143c2879f031609fc9d490d7087a0e241c2887310f24cb440c86150c3209cc2fa8607112e227446388e90b661d1452d42fb80a604d4206840523723a648de86670caa1d2c32c89ab0f12086c3908b9d13f50b6638680df01b2071a0dfc58b037d086610c83128573014c20684052cae3aa213fc1fd04fe0c444c7427f80a604d43b1827f13ee2d7c4bd427f83ae014c09a876304de0bf44c285b32efa22c213ec053026a46e433991628483014c1e195ed087a10748d841d180a604d43c9837305360e0c305840d080a0f0c8d68677237245a432f841d049a29aa0dfc4dd0199037e1b9840d004608b406f81bf03a209042f48271844a0a1c136c23d18f50906029908a83a3037c0fe822d037e162c0e882410bca09b483d822d00a60dcc2068023045e1be48b5426d84660dcc116840d00461be4136424181be08b40df81fd03a203340298135020a422c3c2879f0ce6090413682710ef509b611e905a8483037c0fe8053026a1d8c4c2898f132a25ec35182fd06c21b84468884b047a08cc1cd41fd8b1603342e882e9020a1d6a0e8c05323a608f48ca41bf80a604d420683ff0c1618c43168aed0cc619b46fa834f1d45037e11680cd00a604d420683ff037e07440df80df00a604d439380cd01fa08b41e296f71b624bf416c96950f950746381862e837f07f406f86c5037e275206fc0df03a207f606685d301d5074606683731316176c4e040df81be08b40668053026a) (ReplayFast.packedGroup 6 0xc3e00b841724f60c3c18b88711746414218bc417048e52b42be857b0cc217e4930885b2cfe4994b1a8a71080e09342c5846b183a089c32b801f08a64b0a187c42322424504cc7830f0627652c8a1430f882e0c160198b8a86030abc180904a85f721c493082fa86030ad417dd1e520ad0ad693088712db50abeb8d82af225d017e333805e853332144384085853240c415a91072216416c021849d0236021488682e920da0b44302805f0cce57e412680650b166422168c5f905a10ba638c853905b74f6c4b242b5856a0b6416d911d2bf644c216dd03105be431488a91270e3a127416d42df883a5d8216ec11b0e3a0b6e469887310e24e7c264985f098d0b6689095fb22890b46331805e857312a497e40858296021214cd031056a0a6215bd1312f1608dc55d42998532441c889910b22220efcc6888d285335c6c14c9133223a445c8979131077a1274bcd4299853244a4afd9156856b02ac01a81372a290acecbf8228855f451c14cd89d23c906fe2b881f3037d0a5628c88792c650a4e24d8521098d0a3e24d85213182131a13dc27b1dfd0a2e33694c2850b17fc62a4283883a0a0cb194281807a1284421854705025232141c02b007a0efc438817104e321c4138885b0d9e5b82140c13f08d6024c985961683bf00ac20e81de838300ac9e18aa703822b6a13fd52120a509f62b0947c84f7412c20e843d18c64122134d63304ab00ac20e83bf10e621c4930885b24ca55acb7096172786095431c8257018a07d4419945b04d109c6015803d083a0efc439887110ea498442d87c924ca55acb70961700ae075c1b480c503ea1f9c41887f51142164c2ae88332c7a12740a842698fce1274ca142418942574210cc38f04ed07f6123963083bf15dcb7141db986e564a0e8d5a71745072601d842300562a3a0e3d87f2dc506fe30c8005068a09da0d1c6890965062e9c6838f26e905d639394c482e721ac40b4171855e0ac43db416d83ba170c9674135802e3222082c731082635a4116930d1562103c5e540fd8cd6195c738843303c103c6831845d20b9037e275814909990366ada999081ab56749c540cd894e5b3a060c0172ab2395c96540bb802e0dfc0ef40ad802e503cae5875c80cb10745654053877e126ca244023a6665932010c429290e55ac932814728690076a7a8224802f005c0668053026a10341ff83c50786007401087a307d2175c31480ad09d611ec0328023235d01960568053026a005c01087a3081a1e3420280cd07860fa42e586550a3a0eec03284712362469c52b84f72f9102b60298135002e00843d180cd07860fa437187a712060f1449880ad050211842a3854d224627ec0b8894e815b02b40298135002e00843d180cd120624c42448a1c815b014c09a801700421e8c206878d080a03341e183e90b9619541ff801d0bae18a45f3851d00ca46bc8e691d92376109c2a3854b01be10ec8e291271fe621cc438811f2836216cbab807880cb014c09a801700421e8c206878d080a03341e183e90b96195437185d7003a1b4c20583c50d620194240847b08fe4e442a582df27721c2c10d80c1236244a48de91c7334622b2032c0170042014c09a87a3145500860328017019a014c09a81a30bba1b8c0568021145628e41e2848511762872056c0170da6014c09a83c5078611ec06a84ce80cb005c06683730786019c2f183ee804711c4515402180a604d400b86e3019a175c1e2802308ca0082011c9cd144e070c4c0402196e628cc2428a18803b005c0668053026a0dcc20684050f061e6c3cb86b5003a18cc01085cb0caa008c15982db05ba3a9c06080f104f609a2011c017019a014c09a87990f06133c3698373078602ec47f83b68043014c09a80170f321e0c26786b50da6008437683b705a202ea010c0cd06e601941f9401d802e1ad415b86d3019a014c09a82990e4e076c312872111e1005e066840d07fe0f0c011801d002e008431485c107d1008600b802300a604d41e383c30cc619b42d44017803a005c01180cd00a604d401087030f69008601180cd00a604d438180d9019a240c4978a4d002e007402981350f5a2f242478a28803b005c01180d903b600744fc802105660ad44e9832d13c9008606c801d004228d40118053026a1cb420584051bea2efc36c936d14a228a42788e9e8043036400e8a4d0046014c09a860b0d362bb450d8df50db2121c514401d8046014c09a860b0dae2bb46fa40178046014c09a80170f421cc400e86d7004100760298135002e1e2401187310f421e7c1b9801d0506030410c82b91be900760298135002e1e2406c8a5100461cc43d0801d004308646fa401d80a60dcc20584050db24db44058e9f031a1daa00bc023019a014c09a8373081a0ffc19080ad0f2618a407e810502da005c13f8bae802f02b41ff840d0046014c09a87930c5203f4082862f0f2a1b5420583c7002e007401083c30b52399c3a582dd2772074426f8173075e42120b9c17306e505b605683ff081a008c02981350f2618a407e81050c5e1e5436a837308160f1c1e18ea102da16a43a593b903a2137c8e183af02e706640c5416d81b2014c09a80ad0f26292a082c0230c1603640668053026a1d8c1e383c50b6215f42e092c3149a293c4e989e50dea0ce42fd40ad819a240c05640fd860a1c3a056c02300a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274a17417d884e66040bc4129882a03ce302837281930c1404280f32eaa04a46d584b5019210541df8541272e5f24438849924c26294ab5813f02fa552482e417d85763c6c1218131020e004cba24129810a5d5484640c98be2010c1df823304a6479424082cb265e513c3ed87e1038a15ac2ba81b70d9a4cb40648819001e5e1c37b8e1905621122079c305082a021409490bd01e65524c9f8f1081e703cc8344129860a0214094908d02fa133caaa8f04899f010c15d80350a8259a412397450886133c86642bb81e63cea0bed93f010904a6182808509aa04a4019817d2aaa0fac072939710e621c4428885b079629c42448f0f0cde2ce20bec033187e021402199130a824e5c093887310f221c4428886d24c2216c1e5926514e21154243863d02fa158c832417da0da109c3bf412982520516aaa8f128253021418280433226107409481450cda19fcbc2922c828b0c5c2454129806638dc0428043096a0efc213854132ee609c0938141028e0514439887110f61b3c245885124c2216c3ff83cb24ca29c422c81d70912121c458817d113222843f887b9106204a43db82bb036e20aa26ad7790109133eada98a489831074157448b806654ac5544427884e41b41c8905a88cf19bc2264453a9ee51ca182c085060a114c233848b098211ec02199931f6210641cd99131fdd1306042846709160c142298fa90a76490c439932d09763e6225fc4bb1fb90f1e1e3851a821b55ac932813f049a188c086448b860a114c7d04467860a3e9c229c4c109161074042845308f613348ca445389820214245845308ce12fc20e84cd847a1c7429d95ad10e64e7c9969458897f416c04e80432a92090c1fe8401322612fc83b44678086021420e8a7b27be644cccd84cd20ee12b48cc860508cd13360428043332640da260c48b3336422a245c453010a122c91197552385106e302843506c6106a245d0ad0916010cc898ae72382459404e954904860ff420084bf8412010c20e95f9087a21c412688db054219cc2ab44bd97ca6292245d5fb2109119e21a841d087a21c4b3f978f11b5114e042845308ce36ac7c48f5b08f715dc23d446788a602146d58f7888a7021422984671b563c44042853b0916490c439932d09763d22245c08509163cec7ae86690c0a090c12f8f49047a1c7425e93671eb261a4aa88ed6897b1cec667448b883a122a25dc23d2f11125638e938489174f7c7a44485886a59649b64481a3ca094cac54453810a114cb46887310a25de49468f1088a70214554887310a25de422944699d0649dcc2f87c488a74a347bd4305860a11a422982df2aaa344404282f32db637c46d98fef10e23ec409f926124ca0934a6e801f1995114e182846908a602142408dab1dd5120616f846888a702142298085090236ac78244818cde105c042987f08f50f5e43a87c9007a00b4a2883d688f75a34019952a88d30c1423395551f410f5e439887110a2216c1e6943d07ad119e04284671b563d5a233c0852ef23c2a230c435070a106a206c3cd062f159c2264305810a0c142068461062e1074ad688710bf23fc4330846585e659fc21a8fee862f021418b841705e637c48e583b321d50c5e20e95ad062e21c2230c305210910360428305081a021482e8a7b2119114e6d58f0e81e703cc9cb440d881a4e5a226c4170bfe4a1a182c41d2ec20c12202c66121d90c162268fa1010a0c14554887124c21012182c417010a2aa443988510609113616f9063187e42ba222cac70aae19b45664427871a505220dc4352cae4a0c1ad44119be24332079c0f310e110364389261238e47948b2440ba4ee3c12202c4170086644cc52921b076644021ffc121022a3c621f7c53f26f90f7621a8362810b021482543d9848a58c21e9c435083a01ec99b87cd0a3a659a1e3c74f0aae236a1e2c435073d011e09f824d07b1005e00b80468787005c6eb43bb802e25d21dbc0171899016600b80588767005c93d405b802e016a1d8c0172a7d0ebe00b90f6873f005c9ca439b802e546a1c2c0170df90dce00b95f086c7005c304435f802e4a221adc0170821009600b802486575c648a441db83b608b4aa641db950e21cc4694085a092076c042832b1f29076e0428f95005e564c0ed834f8476416a19ed369302d0cc600b8e56865f15cc11d86fe865737e42b996f2864b17e420e88d32dc621c42b394b92cfd0c86b1083c8862317fc861430fb1221a1434994a886034af44624085a09602145739048810b021482a427b8cd66152042c27b006a0214a6742fb91a615c4bd64085810a027413d4085810a411216cc31108790ade2968db926e610fa042d04b002e021420a82fb056e1814af8991122450ade00b808505f60adc20a86052be257ec16c42b7815600d482480171cae107420a82472a2a5d140879031329600cc20e88d32dc621c42b38c85295a452a157c0332dc50216822808506020adc15742d9b222453215bc2d920960adc19083250e3a20ec211843d061e21cc99699750c310c9621191273296454a190c5b1056e0c3e31a8423087a21c4930956b10b629c4062963524ca093c1b48873265a20ec076830f0e3a1864458889f0fee64440a8430faec2449a15bd1152bf641ea157c2af05f6394c89982b7222d0bee17d88d286030214180904b08460c3c824994b20a5) (ReplayFast.packedGroup 6 0x13c6a309068881b10342d7805b025a545400a96dd18391036064805b025a103425e90ad326e422a25ed515002a307412692650fba1f24b2a440da0d2032402d841707660bf48be916522fe1984cc7840c85fb014428140c98192105c845841d2ec5032602d990f09e23c2a02dc05b2a4612f202dc0c905fa016c20a95491df912f6064805b082a01dc1e880f30266578a064c0c905fa40ca188c1e109b90bf625e805b07a2021409984152bc60bf4064831120d65bb482e431187a2021402d943101923c0409982fd0c16105420e851120ca5dd421a828107864cfa17ec4bd07a20214064805b05fa016c09980c9082a0c44af1906885fb422cae1905c819316cc06483d105fa011602280848b670bf403b83d101e5011620e843d10e2216c43c87bd103221cc400823300890b060558a90819316cc1e882fd010a01dc06482c105fa0f4403b80c907a20bf4042805b00864a04c89903d0662410a2d9c3d105fa12f404242fdad8a016c20e843d10e2216c93094310b66010cbf4956b14e23c9c09f846b28660bf22d9d431083a10f4438885b24c2010cbf4956b14e2534c09f846b1e2650cc786440b883a10f443a87c92f2a102a16fc2df1e0916be20e994b211516b622a800d2c150c4602d88d32676545400a8027048e17fcc488ab2861f0f7433a41c1886a0e7c30282b280b7016c0e0908485f7554c00a82490bfe0c3cc7c405b83820f4402d8085050737c481b405b838240dc02d8311038212741df908b2f9642341418f0520de046c11e871d05d20bec847946721110a0e0b3952305050c460e08311206d13b618d81ce8623016c1e8831109da37c404244ed8b62092420b809f2aa600542ff989109da5c2a188c05b0492105c03b83d101e6027caa98015062113b6b7f863085fb644479141d7a4ee3c3202dc077083a0f4402d808501e656b46f88879206620640f995872069016e0e0805b03ae417216ec2991745075e16e80432bce16c446999a52bd6019443886d1049a075c128858b24c255ac06284ed04660bf2276d56b013600d427694d1333e42f2276d4cf1e2e410216ec5ad05ba548c78042dd91a621d43e4804300ca162cafc824d10e6314c30595e70b6210741df82dd0296564427685ef32125b1478945ad8b5a548478045ad8086579c2d8841d077e234ccd295eb00ca21cc438887508d609342c592610f9255ac09f82dd2b22534c2f784ed0b52642485e45a9848e30741138015055a54540cd958e89db548478642ddacaa3bf202dc04303820efc27685ad0b525b6c438885b14e211acb1a858b24c24994126956b027e21cc2d6860b013600d420e83bf05ba16bc821860500b516be01a809b0c1656442f7908d00b7612cc8484350cbe1b54929875704566224024801f0036016c06b97c485bb55ac2d7903d20ee127416e45af829640da2d6d4d1211513b60b384ec8b535f2cafc82532065167e0b3828289db13b40e0c59f00ee0f440e080f30b6210742b5459f80ee0f440e080f3010a1074bac95ac8aff2144a5543558ce656e20e0cae703810b7eafd8f00838315fc85683550afe0b7c04f8249005a5b9c58b83cd2156159c33781c086ab15fc1aa82de8b0f17fc1238c54881b00b42064355807a10741aa90628aff64dc16f457983e2435216fc2df3336158685695551e150b7e16f8f01013600d42bc42df85be026c01a999b0ac10b7e16f99111e1915e6a6790688ad7652c8554561a99e42b216fcc3f083a0b7c7be8f7b329617e421a8f790cc2594a2adc09b299d144662887d68a1b17bc1b94507903214bc43c844285fb107421e88790f7a20644398801265a06fc17e42c183e60b0483d4355a4f21f1c3e287c910a2216c43a8e832a9e609a0e1c1c306a9140e03b83d109e203ca27bc2470bfe0ab462a44f182ce0b7c276cf050506376c82e44e18d9e095217bc819216d0b062029586808b15c420e81f3216e16ec00285bd04ee09cc367859105561a9c17b82c106ba2074413804508e60f5226ec25f3312494c32b44d583e6561a17ec57105f607cc13b80050b7a0bf4155864c860715bc1814469adce11a2255c2d107ba1ce224ac3f90a661174bc0448babf65b147ab4465ad6e2e8a22cc4ab06b509c671b82712db510169b99396879329b456b43938bf21012182d08d2ef23c4a181c45d079106f638e86110929049e9ef919881e702140648127037a3fc404283050192049c18181bd01e60bcc7d140f3810a150420e843b10e210d425092610c166294ab5926511b63ec409f824d01e6100c26b967f26fe19a400f824b04490c0e7d281bd0a823fcc2fc866108ca29ba0dec635155221cc428803307961164245887110b6498443c8541083a0efc0219977314a4994a438a712c6a05c40a386d10912121c0eb88b1113222843dc88111062003c0db81bd04b20e4c1814127810a032409397551f35049e06481271f35133e6ba835e824f010c0648305010a15049cb9977024e21c409f814124c24994126848b0ace3ea461f863d1f2e3e9c20985ff29ce5374122866f003e18c40e783e91f6e1cfc26c8d6b317e0302224c4132a5a3b9a15dcac7159a19b42aa40c9860a021406482bb02520bcc84342bb810a010cc8981292eaa0aecbbc922b1f02150401a99773332367a15dc0433226122c2b38b6721690ac62fc94c0838b)) (q (ReplayFast.packedGroup 6 0x82406582a120fe0934af4844088bf635411f98988727646cc6a40cb8cde0eb4398854d1c8e56e495987b480b7032c02d839283b703c4a86405b88be032c02d81db301e418a0edc41d03b61cc482d906d047614fc99c445f80b6032c3dd906887135854809432580323e9a065c05b083a00cc22f801901960c94b0a9014864b016c1c4822d08ea032c20e8033187e117c00c832508f7585480c43258cc20c921c4c0cb00b6234c438885b24c221e440c8033098215b461f845f077e010c932956b2c6a29c40b8824f04a21b3c0628593114220c40f782770712006420e96151fc111d6065805b083a00cc260845f00325854ce740cb80b613042b38c3f2bf6117c00c8475045a08bc06584131fce52b47f140cb8032032a23ac05b11a621c442d926110f2206420e80332c261154260856d0ace30fcafd83d108be03cc00c83bf00864994ab5963514e205c412782510d9e164c06288a1106207bc13b8395071241ec83f97130cc63f9a22fc4d300b7006402d845f1f2d11a60178464869f00bc1a783aa88bf016c22f4465883a62ea22fc02f069e5ff2202c7270f59016ebef805b187e1012205c0191f49101600c8fa887a701b420e8533087621c41df945a873b00bcca6439380323e5a02dc05b072600bc5a2916880b7016c00c8393080a0e748b59911005e19848b38bbb07a50e761e8839d08160212206d7dd272d102e20e802f046262ea1cec39d3222421a202d8c707250e7621a84a10a920b8a1c9c05b07a203cc00c841d322210f47f796b310e10dee1988fee859b02dca16405b859a016cbef9164859b0b3482e430582464eca16fc5f913210b36011805a856b093415a9264857b08c4017853926f907163028e9c828b12c424a405b80323f3400c8fa10032016c7f8801932225b6c4388ff307263fba023c04324c2216c04a80472ad5016e30580430c6a006420e843d2bf221cc438824d049e0944400926110b655acb1a8a710b161b3c06281451be61814c84901d08ca11d42f985f50b26226402d88a0828b107421e887110b658d43678a7110f221b4439932d008657e412883d101e618d4299924108de08cc0a28715106a38fca3a845f090e17d4166877911ce1d220a2c41d087a21c442d92412c6a162c930956b027e00647f794691fed016e119888910620af42ba81ef0009011699995ee80330c1402d83d100ee0b7c0a280f3008a006420a81c50086579c5a68f12860b006420a804505be0bda02dc019008a0b7c1e8814500ee03cc02d84a7082a0bf418287dd2ad604fc08380132a950c1642f94b121190bf620a82f7b32a552a16fc0190262016a0a2c04528720062022c01900b604c4022994907a2006402d804505be006402d8131008a65240a242df8262105412381bd0262129c12383b7269a640421b41bd81560232022c045003206f4a1883d100ee03cc042805b0086105416f854105e6461c1cd918d32d2514a16fc019037a0114a1883d100ee03cc02d8131006a3744116808503e64e5c43c82f720f5075e20290b6808b00640de943107a201dc079804311a621cc99680853226579c02d8131006a37441168415008a41ac832850d24b101160de801928620f4403b804501e506f60de841d21163c44834927708d257120dec2df08160bf20a2c01900b610541cd8145322241920a2c41d087a21d43e4991103ad01963a78f5e803301dc1e88019010a03cc03281bd060a0514bad91652502471a182c07707a200640798065010a06f418284170086016c1d9991321510c16bad91c4837b010caf381bd06f60c14aaa90bc86f706f420e95ad10e62144021991300b636aca55908b082e0eccaaa8f58837b1074ad6887310a2010caf381bd295642320dec41d2b5a21c442d96350b164984932824d10f2206443988510086644c02d94ab037a105c1d98271a2ce07ccac39076837b16c4ccf91cc828b42bc93a85608193051485e406580ee0f4400c80f3010a01944698873265a4e7c29d847b0ae206f483740198032016c021812d013e090caf98087080600545b0406595ce421200cc37b019200644698879103221cc400932d0086579c03295fb046606fc8cc40658032010c06480650b1657e41268c53027e234c43885b10c16016c09682710916643c04d83fd080659fc32f867d0f261e440d54271808601942c899a50da2234c43c881910e6200499695f918a60da40628167083a08cc0f98571037e09dc0028e3f05e20e7415585888033103400c84f120c6059c02183bf005609c4af6887128ee05c4270427182ce09c2278c40d0032418c31a859e892b0ca4086440dad8a006600c837b81920bf6573905c8033006406480432fd257ec8464019883a032421e887110b658d42c592612ad604fc02195f9049a016c17e848b025a643c200810908060ff432f837b0daa00d404d93af0032054c72895fb2386082cba197c4860f1254a0642fd81920bf401a82de85fb0324afd805b083a10f4438926110b658d42c580432bf20934302956b027e182c09682df211241bcc87809b0e3a0ff420093af0cb2197c08680190cce593c1bd873b27e2423c183838f15850326064952101921034021805b05fa13c4af38f4685fb016c94082fd2eb6476217ed4612eb63d72064c0c90a060bf48314503881a140c61f90bc8a07032402d812d0979) (q (ReplayFast.packedGroup 6 0x420c0f88043059d04561a78035001e41842249039022a156c8264115893a003c84181152ad26292224c41728c20ecc826909f089241ca1b2c52320210b3e18b82ce85a34bf4226401d801e007484e4251b006534a061ce6d20e5007600e800f04a2030c6fc91b88187030c128800f20e6048c841800f16923c22061c00f2142094400e83d10186003cb998d7f2105094600e800f04a2428400782d106ca3fac237c4172a22027c1cac12d05f50d96007836485a3003c7cf8417049252cc66985670d7a12ac168908286cb2d3478442d1a13e3c241b2904c84a3003caaa8f9e803b00740d8c00f20c103d6112862d0362200a00ec00f213a003c850800f003a0d3ca7c8e971d2608c40f9964d0faa1f3440c87bd10da498442d92652ad629c4b1a9241049a0944127813f08d611bc239858b0b1a46dc07a82d10e8246fc36e992b04ee16f43548711072a49aa00ec01d091b003c841401d87a20fa4135800f20e6091c00e8211064a122e1178c24803b00d4a67809b048e671c20b83d107d209ac2fc800f026e0ecc24586630ab21134396801d049a49942bf87da8917154498c8399240e3502232d7fb2105117ec008f5488b35bfc20e44498a4a2c1a20ec69909661a242c2440f8df61e1c39c4173871e1c6429a86dd043205cc3c0440ba48240220d1c38503461ce21ebd7db20b50e661eb9072864b0c941cc8f7087af109cbd29108878f5bfc9714399864a07cc79f434f801e3e7a192c1f103f245e2171c1f133850b3e016953d07990ad678181231e150ac60a0903685034ccc03c4047881e011a134d1c30246465212bc5672a810956091906e83ef5c7c0efc23520f506ee1988fa28373104c33182b083071484c1c416b893a5eca0a8c53f203500862fe845880334bd40568654801f008400780192eb63e6a07ac4350a36103c32f40f39086090409f846b325e55aa077c1f70dbe16f206dc85b14e211ac930956b027e10d41e340c5882617e4332825f048a539cb568cd32c621af40f081b500b502ce12c818302a1008622f800f01b600842fc86653222635411d998b20ed008620e839d005e0efc1e880c5010a010cccb8e372a4e11949cb887310e221eca0d926110b601e4932956b290e58d4538836902d205ac367859108de0964010880d03ee1b7c41580b3037103160b3841d073a00bc1df88d3075621cc43c887128361ef4930885b00f2010cccb8e372bd66694ab5963532220da436880c50b220964406880f0fce1fdc0fb86df02a216f407781ba81b71074065c39d069d030e050805680b7097ccc484613319015e332825f048a509ccc482a303c20e841d692970cae10d4383875c801f122c02d80cb07a203cc15a8325001e015c3378051083a0f441f583d711a5015e0158019083a015c0ef97a880af015c00c841d0a92077c8158669050200f4c49902c80af006402ad6ed1f4d003e00782b500b609ac205403d886a659a007c325056a016c1e880cb01e6059c007803d003210746f18ddf04d23fb201ec66f00a200641e884a10a920fac09a97b51fed003e19282b5005600f41e880cb01e6059c02d826b003210741df800f2b52015402b81f501b657b443c8871116e21b4930885b02e24994ab58d772c2e095c31c86cf0c7a030c247848d04aa2114224901720361de43bf87170731003e19282b507a2032c079805b0942152431a84eb005600f40b38019083a0efcad4805500ae07d40f6934901b63e9c6e98dcf0be257b4afc974128ee0b8c43c8871049a095c20488b724c2216c167956b2c2e1fdc09f846b091a054428a844901ea5564bfc800e88931b3c0b3826b0ec619cc1d6854b1a8e05c46358ba106c2190a205c02b007a0efca3b88d30d9e21c40b881c8864b032c00c8fa32f620ad6065840b056a032c02d8325003210740198ae71dee09ac22496151de1112600c84c10ace1122192c03307a2032c079805b003210745739615064a405c33780a10412006420e94cd048a0934adc9265092b625480d432595ce0c94209866f0929133e20981c6897f097ca664495b0fe130215ac2b5091700640658fa4856b032c00c8eeb00b6032c1e880f30916125405080191fe63fb415a94cc892b016c1e880cb01e6122c0508019092a15242508ff30cde04d4c0e8ff6892b0284135883700320f447f98de50cde5334122847504be10da245c0cb00323fc406580191dd60f4406580f300b6006468899111fde122c7f696db10e621c4996885b2c6a162c25f96bd1fe9122e00c99111fde12842a4848b086a0b8a245c01932223fbc25085491bbe378c050820904d63fd4af695f905c621c4126840924c2216cc26956b14e23fdc09f846b08e614fc28a8a9315ae5564403822705222af2065c0cb1bf2016a1c9c02f0915032e0659085005e0e4c245ce0b2b910e4e02d80cb210a010c01783bf07266444b6d887310e2506c930885b2c464994ab58a71049a0da4239846f02a21fd4059800f03625372234c3fd2739032e06583d1010a00bc234823f0476549c116908b32224e5c43988712836498403c92652ad6043c126813f2d5a007c86c937f20ed11d6267954088d3032c1e884690109032e0658c9331a9032e22f805b0cde032cc6a823b07a201441f5822d082664442ff907716ca1524bda907e819719bc017841d2b2608b411d8f490142) (ReplayFast.packedGroup 6 0xf3c7cf84e70afe6284900457f847615cca7c987522ed139e10c908285af15cca95942a850300bc273421980ae10cc14082d706f6108c47682190aea2d442058c47283621ccbf68331088248ba2bacb551f490dee006835e843308641988bbb08460decc5a8dcc86f70e748b3421997763fc47ee8fcd03e60dec293844310f220641af8219001a3fda16bc057050205961988b0d11da10cc0b284f084c7056402641658cca06e42a68731075a05943da82d70d6e1bb20b2c0a10cca06e42a68731075a098c3da81650d6e160ca324511849a04fc5cb42818a220a042ad856d96a237e22adc40b2ffd0a06288802f08460a04cb7919085030954140451180ae23b4288417383e605ca2acc4230236127422e8c208a3700ccb8445119f3600cc5aa96e5202913c6332824533124b2c9ce43cf81420eb4332825f048a0a8a02bc48f079e007402b8f9d0a22102c211801d188e506c43984f12fda0cc422091f689e3153427845119f3a4584b26941b10e60cc45f791aa8a07108c2968c852b5513c62fc86630e62003426043cf803a015c2788503234e00747fc916f0462311c3e9928f23ba11741e7856720e6117400e812328f2477c288988523cd144621a8123003a3ac475786610bf222fc2a58e9d0e9e43c40f2849d09921c3413393c90c520564cd94503803a015c27b850300620074c0591710a1b108cca64503a352008c8b044f79fd2666c7fd44f1803a015c278916f1ff24784a7c91a689e3007402b84bf09e200c400e84f72dca47aa27bd4f920bd13c62fc91ad2352458415e802f04624d748d9824d26fa198c74e8521235512fe7f48b551ffd015e0508057014212fa273c52704624df2270c02f092f5ff4205c23b0815123e00e9090891b108c1ce4461b2be5932205c23120b5101e01783eb84762ad21e8c88911ca583a131c2630ea20e8cb04430184c60e8415142898bf210d4144835a822b15cc37f40f58602181a06dc417048e016c096808c80b7105c27b401d822a09ac41b83d100b6031400e405b80b6105c08a824919a61994a5986bd04d620dc2fc857b08c25554007840701b6101c02d8417022a0924669866529661af413588370bf215ec23080f50aa2003c839955507a20fac164821701ca628c6578d571a062ccc1a08d3d2d26125c6ae440780b604541e89511025a137207ac05b082e04541248cd30cca52cc35e826b106e17e42bd83d12c62597c27340dba23e3d54a3791b680b7016c06d800f200e003c7f5803308ba0f2c427885b091e102a06dc05b001e41cc20380f52e6208ecc61848d0f9a12b406d448d8086003c27887cd24c2123489b952f23fd05b6017807881eb00742d8800f20e6045407a81231bf246d207ac115048a6624194801d001e41cc33285f90476630c3e680f507fa59fa07ac24504be19942fc94e719a603d42be81e9310e1ce202dc11504d620dc1e880c5001e104c203805b008617e41b9900909c21a5c7df410d8a625cd202dc11504d620dc1e880c50a06003cb99800f20e608ec203800f20e60454135883709e21f543e6884124c2499412684a7082619941e885f9048a550409a810d19a615f42bd831b0e1a016c1ab816d2a69140e08a826b106e0f44062840709c30454135883707a2129c09794ff02a6104c33285f904be0914aa094dd15fa334c2be857b03660c9c02d86d702da0bb41d3829e880f04541e8840709ba0072247c1150cca123a03ad25f00e91376332825f048a1374cc49253273a1a74270986e89e300bc03f4407822a09ac41b83d1018a04541e884130cca17e4a73985704be101c122857d0af604d466984e7b312016c12f84e1ac0a05b414f414582363eca08ac145022912f6019957484a319842fc84352cae105cb12824707ba4bf4a5641b188260b24363873309cd051600790610852104c0d8800f04a20ecc0a284bd1ede402401581f10262062409f99050e7d12f600784bd0262091c9a6873f027e600cab544bd9dde00ac0f896af292652fa0a2c4130766003c278814509c2003c1798fbe828b104cc87800f025e129ca7f9011008641cc1178145201607cc10c923f10b6204a0a2c00f0826643c6f6812f094e53fc72c85f90cc2490443287e32ad649940a2810d027e0934060942d0cae02dc2cc869f25fa1ccc3144251882606c400785f90a0609441b984bd0156427c00790730bf2104c1b9815f0966091c1178a76897b17e420981b10a0609441b9800f0266143425e8f6e8a1b17e40d8841304a204cc02184292a2a005460e824d30060252128c00f1f6609441b990088a07104c0d8800f0bf2140ca18837302be1444259850c8a23003c0d8850320e617e420983732862057c87d9139045e05041cc450da0e650c411783988a07003c7d9825106624022278d00909c300d4ccc4399806a0e64a8a44d38826091ca8a801505090e661238035299e58c498c8399179912ce0a492ec8957045c81c41b1836212ac259425180860942259c00f213e60343e6964c880f198420396590965130620986290ec2137a259c661082617e41cf86591aea550a255c3310229123e2fc90ec891b010c00797fb223e54bc8db447382b6230208ac00f213a1234007811520c10d3e11a9072822b0454167cad92c990456007909d003a0454167834e8893307400a9514859f198400790611e12)))) (q (q (ReplayFast.packedGroup 6 0xac01d8521174656c44398875029a053c42887c91d060f34a5f845b03ea07b40db95a4822300cc45140f784624f62061c02f2e0101c61c19810809b013403880f701862c340888173066207840af814120e655541cc822f20c10786198815f20e6555486890fb045e07820b9c0c3066201c40618b0d02e6044407b88ed03fa402c87e996b241107f6026807101ee030c088817320e62c340af88ed03fa02a415090731f663f440a081f3045e0e3453a8a77061a29f20fec071018605f621983d909e105ce061817d066205ca0bec07101862c3407b804d198d05ce03880c3161a03dc83990e51fd60e4c8db40c3818603dc84e40c3822203dc06190730242105c03885f91702126425e8172818705cc07b807111da05f48039201295621649d180c282fb05cc08880f700e223b40be9883201505f608881fd01ee05f20fec1730ae634c407b8f9e82fb0484839417381ee420a088c0f7009a413207bc0f700e20444aaa88ed009a108c0be8b0d0662057c0fe81731b3e0dec13883ea88231fec3fc87ed24c2590a1f5c331161a23b488190770a822fdcba5427180660cc429797110ace06e421383b504e10dee58690d5230a103482d42718aaa2fca0fec04d00e205f4088833101ee23b45aa914b0a4e23b401a8b0d20620cc48a58a6f330232120bec0f700e223b40b9803324cd05ce5aa80f780e217e4088841717025554476804d02e62c3419884a502be05f407b916921d646548e58d9f022614bc64287f92e9503de2fc841717020cc401a8b0d084612640fe827102824e5c43988710fda4984ad78007330203da138d0e90a0e0faa0fec331161a55548b3905b219a044c138938b03fa41b20bec423224a441488a912303e608bc259958d049a091cb8581cf178606cc983940282e7044403888ed009a05cc0be91c30a760dec63890ea86f714ec476955522d2105c1d991cb232a052409093cb0ffa21dc456417d809a01c408881730bf2105c5c084992aaa05f48628423272e21cc43c88710fda2064930837b07d6050420d80f687d7135486c437b88224592138c87b0ffe21c40a4852f190a05e486c838d219905f60889555009a01c40b984170bf22e0401a843302f9062e21181490a5e13fa0bec41707665d34221887910e221ec40c926110ce1ffc1388423093205245cb8501049a1d04abf866302f905ce476912522424454aaa910503e608bc01a818b2256198c12394cf1966019c614411182e60cc41f5837b00e205cc026853516a223b45868d9f08460444724931c8a6b0fac1bd807102e62c34476804d16a2452c818911b02220e4a247cc8f2c210fae0b9833107d5106e00395ae87d70dec038817311da01341f5841b203a2c347db8111190a656a20dcb5506f51036b54811305310fae211994b1f890dee038817307d60dec5868e0b005e39b4c6e807887d705cc198807102e60dec58683eb1f62044c7ee43eb961a3ec47f78fdd028214bc64287f92e9604347e683d91fed0dee0b9807108660ec41bd4393991e63121bdc37b00e205cc586804d20620e4c08b9046872700bc03c87cd190a448a1bdc04d1f790dbe01980c08433107caef417384320dbc211807111da666c1bd8173234608ecc32437b82e6405210cc36f08460dec8c88fed047608621bdc36f07263e6a1b7c42300e223b4026836f0627666c189436f88460134890804d1f7a00bc1f5911483af00bc0b2c23b266d0306b7894a080e301c424740b59956541a038c04d00e2105c3058e1b03ae198422685670afa15ec20d8085003a420484a80332e2101c602681d70cc21034038802f0846021400e840b02ca01ec3e9941b0ffa21cc05a8331115a0dea05ac11d08461504c329161235605249e54071848a097c042801d00e229b42a080b480e30914cc482090cc2097c14f836f29ba005400d85f908262d94aa080c116ea195c2e08070816b02d409e8b7b047641c2206c01d010a103429a85411ff6159c20983310372539c2aa83b5084e02a455e457f8a8a14bc8fb45359fd200cca959396881b666c7f4437b9ff661948d441d783ae123a0f0c1490731075e0f0804d010a00740eb9175081a3ffc20b8035048e022ca8a801d22ea467c117837a89cf108c712439d84624cda0ebc04d03c200740eb8417006a091c045951520be091c20b801d06f608bc838437b810a0dec1989631076a1504213855519450dee042860b1c3600741bd83b3073a0a241da8541084e155c651439d9d6a37c4722437b8aa25d3465f86630e6e109c65141d7809a02140f0801d03ae102c7e7822f1fbd075e211837b03e60e740eb8fde86f7108c7e782198a8266720f0c66504be0914cc494dd03c206d494b8657086a5ba4a5c92cb0e5a16120b9c541261d05968c798651fbd0136a68804c80af4804909972f2411013602b804d161a0864476843302ca0dec0b98f9f20e60a8487e8117318a1f3464283cf86624822150c5730476507a0b9d0731fd646e487291bf22c62eec0178117071e07cc94c807e82cb015c0b2804d843241cc02b88ed079e01347cf81730afe0a820b9d0732372458c8da8bbb02e646fa026c26b106e0132150d2012426048c22e85350e32634a026c4330bf21994b2b80a104be0914cc4939d252e13c4a6e82a10602494c2d38157003e081492f804c879f0864839805711da) (q (ReplayFast.packedGroup 6 0x68c22c82472c59040e0568065082e538c08180f70036161a081c0ad00ca105ca718459089903de219859d1cc60f943828c56818318b4971972c815b024c05686610cc6019420b94e3095a00ac07b92070886030443a40f783e207e483340ad80ca17e420b817d015a1af493e40ad80ca105ca7184b1086617e4b2b860b1c3612bc0be92fd012603dc08784ad00560134a6c855f25ea195405681b90c4a1e24207934b011a004405581a70592491c0d4813f0206076483b83d7083e06220dcc417321905f6226806481ef10cc2fc965700ca105ca7184af096212b407680930c16386c02681b90c5a5cb42b392fd0d7a1c34a6c855f0cb2093407b8c3102f906e6123806482fb37740fc8ddd03e265f47378e6b02e6461207dc53b2f19024e049806481ef17e4b2b860b1c3612bca6c92fd0abe19641268423007602543ed87dd273e1f2494591cb0526470a049c60b1c3610cc2fc86652cae105c12494e32e5a0e1431686bd0e720a2404997f70839024e20b85f90cca0924316860b1c3610ccb2b94e32e5a1af413e94d880cb019400e909100ca17e421980930cc2167473192f502fa37ac07b8065009a05f4777803b1fd6401c07d8fd128be501ca39417d8126198421985f90b3a4bd47318065009a05f4bfb81b901ee0b140f88dbc8373024c0be97f700ca41cc33084330bf2167497a8e6326d603dc0dc82c482fb0194839823b01264dac02680fb1cda1f44429817d037207c422f41b99cda1f5440c823b296905f68bb8f3f28be458a07dd7f701250316232909c8127024c0328feb012601940268f5500ca626c0498065054246e2049c065009a024c06284331dde402c5868fb303f200cc1d895d32011031602680c500ca024c5868f1f20e6045cc6287cd066232147b740c580ca024c839823b161a311c3e687d124c2214c22590fd0fae0f3a049c0651f3e024c02680651e1103063e494be8127639c0328093089621649d1964d20c1024e9009179046252449bc4065809a007406080931dda00bc0328423018a653479e40c5803a013406240cb8292047408640c58b6237e47a94065809a007406080931dda01940628f3d2c9a506c439833117de3d92062c2df0127013404980c11dc1001e07d80070131024e03280c1009a024c0628331091a3d0a062c41f0195024e04980648183031400e80c11f390316032860b1c3617e421981b9018a107c0328b0d018200ac02681bb02fa0b8c138431f8076114a0bec0c502fa0192138d5a31f6105f6275817c8377031420f80c132963e92062c0c103760192060c065003a0304062831f0b6219841bd802b083e149c138437b883e00ac6fc840b26f24cdc3e8851d0a5a1f24082965520d903160608065003a0314a90837a863f030418f806486f708648ba431f803a0cc484a42df80ca03163058e1b0189086601d94de837319842ce8e6325ea03de2fc86612cae104c1ad83af1aea06e2060c0650126102c72540b388165fb2049c33102f9019602680c105be01940498f5716a202cc7bb8f571bf267247a040b388663de42ce8e631eae1d3c7bf853f1bf203dc7a04093aa42024c16f80650182149c10c409385be019406095210076024c01d94df0166459401d94df016610cc10c831f0b3a398c3a7920c863f199429f985524490866211802f12ca4cdc438823b24c238cc126936b234502ce6fc917f26d609340594093a38237e4a6f917c80cb019404982df009a2d44782406581260b7c060804d0432602c0328521063e3cea032c42308660dec2ce8f591e76398c15e806486f714cc017839d1e89086602680c101260b7c01796e52fee3d6a049d5210182024c20f852104324dac12695cf255d0c7e20f8e248433024c16f80c104320c7c01d94df20cd0c7e290841f09d600bc219866517de4cdc4388875045a49843e48e33297e09340f4829f075a13c210cc0930a42107c16f8219005e4cdcae68231221d08660178df904324492049c533012502ce7198c311655024e16f80b302ce18d4211802f073a024a059c0b305be602c9fe81d1220902ce29982df063e059c1358635012700bc211803b166a2594439887110ea506c93087c92c46024c04a94bf017e0da40f680b2863f0134052825f0cca0f22186d7fb1eb10b7e060804d061a3bc4211803b05be404c1bd901526d609345db9261063d0dee01d928b0f8e21442258fec85bf00ec211843305be40549b5859d049a398c5db874f09290b7e01d842325161f143e4926110ea025412682df2702406a186c0c1061a0e4ca90802b00760e641ec866106f50f667eb90290a72114a1ccc02b0cc60deeb72837a87270134770430d8182199418698ef06f717e4211803b2a423fc49c7824d1c990c36026999b1dd507f6211926110ce32345cb40c1809a007406081fd2c9a1f443e480232caa3d8a0fecffb1dda074621196332b4e595208cc1d12ca90306026801d09ee03047b191712a4237e48d440c1803a13dc01796e5009a007427b80c11ea6438c9998118818300740fe80c120be0074186801d1bf200bca50857310a634c443a811f271a02146bc8f65117e3daa060cdad01da00740608f3d22e239940b940c1803a0304186d8e71ec5030601780c11bf107f600e91a9005e07f471642a1807612e2138d33703fb08ec8c741e182961484ad84173877a) (ReplayFast.packedGroup 6 0x9a61cc920483371f5c447962a8223420c061c0650b62007406181111bf209140cd41119c6e04420fcc23b2e5d066e01984210ec60074b7185670c564bc41c487630a5a1d0c2a78d96822337e477c8dff203202b481040c3803a0e749a080c3087e21cc43c8871273e21b443381111fba3fb47f7871909361d0c0c18779090e13f2088c43f10e6506c736906e8187473c8cc91c71eba3fd438c812300561a42032c76300ca030c839805702220a24736823b0fa209144298aa7089606947b68f6f0a4632fa061c763003a0cec1c9876306764d040fc80c304d101963b1801d00ca41cc02b81110ae60914144823b198a066c150d6ff0eb10a265a68eee83371d8c6a883c7198904468da8feb056646dc38c849b075e0caa02bc0570476402a032c763003a0a84032828904e10196150876306760074032875f29761d6497882e105a64ab434286932dfe38a42d582c70336320408890ca80cb0a843b18064872700cc1c998ab087e21cc42894a107663bd21c9c03330ee37e20fcc76306764d0421f887310ea506c3e48269005e39b40fc94bf1e9109a67f895211dd507e61348e6d03f23d22150c01d0ec60e4c19d96910ec60a821d9cdf9203a40546fb8df301590cee7c3839d0a5a14e45a6921a8543153c15043359a560cd4685433786762dfc64b8337193d0cee1d9834d067633e21d9cb99066a2e3a144d2f105110ebe01480311ea90196903854f00c90e7629c852d23810e66b97920a835f2a5c560826f1559044608881ae87271d7c3ac82d30d0a1ba21bac3752be902c625a80b0870b09ac136437b88260a1219fc695067d0dbe2098b6486cb10ac6da4341b35e4f2215fc033057d0cfe34693f886730074a7542f585ea3a32199d97b1a190cc629983f4865b05640d6432b8246348a188c085225906be6a98b9f067e347207fc1ad035e03fc09d42e99ffe37e48d642d1ad0a137a162d4c909f9013602682c505a214f489c42e38966448c0a090e885bf00b40188ee085a314c42919136858b1514b8c852d22810ace8da8523236d0a866cb8d950ed2351a026c04d214d0a261448ac085274fcc839428995be1db4571427d953a6054555427195c22b7c3b98ac084a300c469141d9817200920e0d7ff238106e602584330c924a7c1f241a399aa5f4c6cc87691a91066636c971683131014a6287ac830305cc2828d2e82e705cc1a283391a3105ce67a833319f90516b7e96a10a1e079202bd00b00ae46e2088d3ab1a2a0cb469c4101ad4e379c1998345155d03de83990f9028a401a060d00706ca4022049c74f0a961eca032cd971b261db46a3404da4420caa00ec01d009a024c848404d809a019406080f70bf2070207bc26b106e0622060c0650182589407b40c1809a024c784806501260444b12810120e601341928211082e538c21985f9048e0acc0dc801b002a0ab4a8a8181033606640d183dd2f7e0a2406083f307c2192c0e7940305a60b0c6128c4f068230d2080c09300ca105ca7184ad02e60444080812d009a0c94a8a8015183a0934015803b085a52fc3ec80948203013403284170bf202ac12382ad02020232088c06504d620dc20b84330492334c1c294b329c6044420e806504d620dc0888093082e0924a598cd30d7a10cc2fc86652cae538ca6c85a30cb200ec1268173085a02543ee87c900764a2c8504173805646dc58b9208812701340ec801d1e0e00740ec809302e601920f0d34d285905ce0b9955d20bd05ce19895c32cbe092404296310afe05cc25995b083b317e4032860b1c36024c0c4804d0383105ca71969f094a105c12382b331f2005405581332a29062620b94e308660cc42fc86650492334cb2b9631282e168cc9d417d805a07ea07bc1d901ed02c629d971c8127024c058804d003a3c1a058c0650162105c2fc843506b612a412880650c16386c05881110126013400e802b02fa08441f68247031207c42454189805645d458b916082fb467c0fd905a8223105c2fc843506b60f7433282492cae0622058c093003a02c4088955d22e1044600e81110232399473080ad22c10446015956522e502c600e80930056019420b82492966159c0589861235102c604980b109ba04420b9d5b721e5044603282490cca0c44a1341038076644a058c065082e0924669870d003a024c05881031d4a0212081c423024214ec84a8bd52d9502c68ce90771cfa39e48c780ad83c205ca049c04d0126019420b80b1076603dc10880ad086605f41f982470382006c1f0858b020665f47ab81111ef1040e0818f0f045e07cc6124103b3363cea058c065020602c407bc41729c610cc2fc859d01ee398c00d92531d91040e032860b1c360764058c0ad012601340be804d07e608440328103045e091c0588c248207040c7a041a3882e538c22c841729c610cc123844d2c5a198c0d141d9882e538c25784b1086617e4330965705a105f67a48b551e9d040e79d8f4506de3d0a056c09300ca105ca7184990866182c70d804d0bf202b408183dd0952091c12881c131f206e410880152a2a066c0cc81812f7e0a24060817d03b2142410b83f318ce31646128c5d189e1dbc078822f20fd0766cb085a8837714fc83641b98156069e09b808c83130a24060417d83e265f40fc857907ae41b408d82e8820702b4032841729c610cc08186630cc2))) (q (ReplayFast.packedGroup 6 0x75a084c1090e86006c056852d0ec600742aa82b6857b21e443888b710ce0d9215bc76304a6339a084c01b003a415a056c01b0ec600740568109029b007483541098e8615540a640ad815a104c296801b0ec60074084824911525784aaa841f0a5a415c21f887124c25b347894109815a042400d82b6829b14b43b1814c856f09143b1852d003a3ea43a18413056d095e60c80b51aa902b6084801b0ec600742a980ac83af0ed42138d46815b14b43b182bd015a1d0c0a640ada0d602b429682572aaa075c7894257883e14b421f8873273e095a056ce371f92451c72d9555015a3cda15ec52d00ba1d8c84687431b2e1b543af94bb0eb25a3c1c086850d2630141719809003e0cfa12bd01915e63f9a0ebc41f087621c493096cc8213042400d825703ae1d0c209841f0a5a1d8c00e843f10e6506c623822d056f22a4c5b41d7883e14b400d81d7087e21ec3ff80cb20dd075e20f81d72229095e00e908d083e14b4018937d045a095cb7142898196047496c41098a5a006c3b1801d0aa60a243a18d970ebe52ec3ac852d0e86365c1c08c050e0a01dc259813d02110a2600d801d0512007482b88d5215d0a2620f9129238e2e8c0a4811f1c91066e11a971e82cb085c6be414d8566365c1c192f1168e38a2059c03308f5006e059909f0166006c3b1801d029a05943a1819b051204cc839838f089204ccb47824701b6134c6aa934d031a1cfa144c7430ec60af43b1801d20e60e3c144968f111a3552144ccef2f32337a0a6c0b302ca066c0a68288854708d4163414d9f3e094c21587431b5a4d74118964d253a211c3ea87cd03de07ac40c88b724c209d461386432ac60e1c367855d0b2a0534a5b428982ca066c0598feb04a659343ea88191b7241ca0cdc0b3003641820b2c1a10167006c00e80b302ca066ca18907705120a8c12982cc8547108416991668513473c8c48f8503c300ccab2419b83c20074059816503365344af6887124c251ac78641e1803a006c0b2819b0842459cbb0917c8337473cccd921e82cb02cc0b282a30336107c2968253051210fc43892612ac6540c09f82b7286204cc78c824703c10a26ae7946a833702cc170801b0ec602cc1519431026605943a1852d082e007479d819b219a091c06d8289269a0c160c7942c8547059405982a3083e14b420b8253060a10fc438926128d649fca818001056e5c247a6946121b90c16129841f056e094c8c88e3917464364438990f24c251ac7a442a3803602cc0b282a305c3107c16942a3883e14b420b876322ca2e8c438926110ce58ac866990f1e7600ec15e809482cb02cc00d82a3003a50c40b2841f05c20b4e01982d285c350c4296831f1eb90b4e18b96e282cb05947a342a38166006c00e906b083e1d8c84682a3056e0af61268417048e17fc226862f039e1c0497142a38066107cb0a91a48167006c00e80b305460af41299077059b3a146dc42c7a812311a15ec4e11fa90a8e8c4902104e314fc27340b38036007405982a304e10ace6cb97991a8d0a8e296841f1c4a094c00782a116aa0adc21f887910e222dc930886728d63ba47f18fdf07ce0d92150c2530a5a107c71282b71fb909c600d82711f2d0a266cb92f11c6109c600d852d005e09c2059c52d0166139c7d440b3a2da02cc7ed427188164df20fcd6e52031078eb72918282cb14b401d845320d501968b68ff5057a471a00dc01b013e036a00dc0651f3e019400e801b082662ac7cd8033038d030616b8fa480cb05940f180c1213e1d8c00d80c1003a41cc0d0823b082609c403241a1803a42920b2c0c12105035e12284748183035c2d88df9018241dc11d802f07dd030600e934101ae006c13588370a5a0684060802f02ca46620d0c52d034200bc3a1852d08261d8c9be822d047622a42ff95411e9239dc6cb8ae30c5e15ec2be819b031e1cac34f82cd21b106869a08f5d233200ac0b240d7803a006c06b8289014207e40d04289803a006c06b81f920ee08ecbf18f852a4248b20fcc413293a50aa06bc0d70142068406b852d018207e2138d9850eb24bc4c8341f9805e466411d937c81af035c7ac95212395035e20f852d005e05947a495212329030e21e970126fa21e41a983470b1d015e7ae952123a9006e00d805701860074804900f01831d0c06b405781861d8c02b91b723fe41cc903871902461174c694057818603040fc874320e6078c11d8763003a015c2b98245198a0a8466840d78142035c57142698e320caa0fcc0c10186007490281f920e5030606191b5018241ca061c01b003a030cc5580d704d23fbc019838884d30284b7a8ff50403666c80c40c38036028400e80d70186068683b823b048a2a9a061c0a12dea030c08891a504765fb2088c0312e11035e05087632f321d64978968f28c61a14138931f0549030e8e39199018339b4948830480371d8c00e80c30222006cbcc80d70182403c80487431b2e069457140d7a0e61d8c00e9799070639b411d87d50f9a09a4420926101ae3dbc8ff842f255e1c64091824d06ae091427640d7a0e608ec032c743048a334200dc111018601943b1826b106e00740f18eef0182401c80790091bda066c24d842f00761d0c7d982450bfe0a2493088672ae6025427e813f049a11ac15181cf044a0a7caac8327003e006c6cb82010342035a144d7d5200d) (q (ReplayFast.packedGroup 6 0x5e0c7fd4353873a008c84183531ff2010c2169007089e213c43f845d00a6649c31b444fb01a3fe21a9c23921060e740118c470f9a216c1a982cd2105042e227845102150e7622c8fa108b60e74bc1802288b73e6c22cc39d0502008a229c41f00623672225c0cf07af019c6b7439d873a008c1eb88ed21063e7c11c8c470faa1f3445b9261214a10ac1aec35d00150f5e8418f9f04720f5c466920087af08e462387d50a3242842b783d6875f15dc54a4367885a5b34957836722790e76225802308a60ef41d78eef200e5f54803849b007610b4930839d105a025480785ef06cd0ebe2298239075e35943e687d110a61164a2f845e88b349847b6839d085a4abccaa920488a73fac8da8f55075e359424d842d0f9a498400592af32aa46f2225d0a121065b247cf4449801e425a20ec2532179106e3d994bd070206a2207c233000200249d3919e811f1ab404741bf846e06fa202c00f21250d7647784f92ac5093e2f9835d049e4b242cb43f783e615c4c9e43f583e615c4004800103950fbe1258aa687db003c7ce43eb8a9a149c0538ad687bb149c6b340718e1a01c21ecd1e524290f5ebde9072819f15c406743cf829222021e4d7450966057c5e943c781ba00da1d9c49b0a3e1c74261439da4c251aa1ccc0dd1e110e4e12990a4871308dc839438780860524a9787db0fbe4cb444596c12ce10e0e47690a486a749048ee431784da2a620b4c4232fc1008e8328023213e05a418b922b239a05f47c1431782d2008c84f83172bf6472a18bc1f306a507069ad812307ee3f920b4c1690046070485a809b01d60cac56d85712395070685a909f00460e0c18b8fa282d342d484f816903810d4e07582110ae231f20e0d5fb224505a60e0909f00460e1c07585410ae22b6c6c7855506a633140418bb320ee0e346a790c90f4230346d2816906a22d3c1848d0e870f008c85941c1838242d21c1d1cb203a0db601882392ff9070684f802303810cae2bb97c283833e8c11c81c1062f5b2484341c1a29633848e54023a0ca008c195909f038248cc8e6854d062e50c47c196e72c963a0c2d69230862f108c80f80310756645483d41c1a13e008c195831703810d9e126938e862f50c41b695fb1eb200ecafc97e9049a4f048e741c1a13e008c19581c1014e0c5c8118fef1de615342118185005a2b5c2499612862f08e4bff8e4b1eb1070618b88ed07ce3e8c11c97ff06ae473a011d0b500460cac84f81c106cd0db60078f65254646aa1b3c36723824a8c7bb436783a257ec7ac4347adca0c3600097e88383026c18f800f23d24f8c8d54023a13e008c0e0901f243a3e0c01496e52399070684f80230382404c7f798ef1de5070611c81c11c960c32011d09f0046407c90e800f23e623b4918842108c1008e84f8023068d0d5e44d81e904a608e445285670bce162cbf288b31172506c3f18fd8804723b41f3802304a60d5c9a8964d114a226c3ea856703d222dcc1b85e686af08cc21184e7087e37bc1914023a042008c90f432ba0ca42d4828909f068e0cac05580e514ce0374786432b91da0caa16cc2d904290cae1ab854106550d5eafd91ce86a708dc83b4347a13e003c84a433f90e2498493f80012dc90cee119857705f10cd612997e4865708cc92188a710e621e44388577265a206445b8e9b06cd0c7e1f38acc82c31f5445b88190f9a3a6c0b091ce862f003c8d584231ffa0b860188e1083ab08e42f88253085e229444d927f11de4794ab196670c820754942803f06da52da169d66520ed0b3611c97fa858f05acaa784c8856f10cc12bc00d073d0946ab187e30b0102b601882392ed23592026c0ad213e094402687630036151415b41d7815a427c02681d700361d8c1da842701522b0206ac11d01a9075e00d804d015a00747e1914f221a448c61b97e2809b02b484f81d7009a0924056801b0ec6094412b84a702624d3439f8cab30e24b1483b897907222e7c653834d1a01095eaaa907707220ddc2a2938b10f61ffc0bc8257056705047914257ab6e40f2128c0ad003641420ebc0ad213e02b40eb9077280202b40eb908701aa3e8a0ebc04d015a006c00e8fc3229e448c0188421099d04262a281411c0e4e2a06ac03101a90136056801b0ec601342a981092aaa075c12484170ec641dc1c88d4704a2365438c90a884a332fc97783350e024b8ca7341d7803602b400e914f227245048918f31037b1084b634109815a427c0568fa3015a04248438031314e0352084c01b015a00747e1914f22724504b8191228197091c05ac1310826671c0de40ad815a006c08480b503421d8c21387430a6200742aa82b2816b00740568109016a006c83990a50e860e443b1824508260074454814904ad02d6084853100361d8c2a981d7021202b4839839100361d8c2a98531003a032c20b82491152094490287431a9a052405a8c0a84a31d8c00e9073072214c416381212aaa00741698f728197032c08480ad20e60944144900684a3094421587430a62126c09093b310fe219c0a4850084a314c400e9205201e126c090871904a1032e08480ad20e6006c3b18553003a46d41668121019655547aa82d382925b34a99810c819746d40908feb2766221c3ff80ca859b14c43b19163237a0e5c163c7430565042600d904d015b02b4084826b0a5a006c3b182b78aaa) (ReplayFast.packedGroup 6 0x942044c38502ce12d4076812f01122dfc5e9818f031a061c6538b130416325c185841b1d5641fc8ed834b0429082e155834305ea08548cc41fb870a003c1408fe911da40fc1fa419b801a420a0bed1b901d615c406783d715b50036105817d001a0b9c0118f110076644c82a417d801a0b9c105800f004600e40be819b082a07ec7c791fd2c96006491d41fb801a008c01c82e70416066c0be800f03f607842a680331b9204cc55f841f0cfe5b8c22a85672c16138c25284a30d0e60ec34f41fb83c23d9a0cdc02300720034173820b07d63e3c10c902c82fb107c0cd81fb1f1e05f491c41fb882a107c1888367005a592c0fd82b7246d0d9eca58f88833741ec0cd81f702fa3bda0cdc19b2049077e0ef937c84170d9c0118039001a0b9c105838311da149c82a83cf21790e0e00682e708910d9e006802305ce107cca590ba864f14bc1e74311801e652c8fc420ba862082cce4902c8417082c2a683112862003cce49000841750c420f994b3392409200cc4330b3a181400c419fb22600042bb9710804b0f9c02580352862129c0989745289a009400b9345016e2c5464e983f08121b5c2cd819f2e7a08ac65583ba833f23b4194832729761a7c10586e30e5e322c0cf87ac82f712240bd431187ce0f72173d5fb001908361258233154d022609f942d2fd608349658cd109f60222106c13f285a153465f84f301134d1465d400da14600340448039004602ac1d78311035e057c259836720e60e3453e93d70732297a0d7c4152abe04c4009808d2b821cfc65581af05ce083486483ee86cf4a8c7964311846602ac188814906cd06be0b18dc532ca06ba1b3d07304960e3454e90c914ed0c461198f2d1f7e00b4227807b0aee1f344529261214a18141b34089804600e40068088843710b424f8113072504661c190a0811309941c48415006a086c08c8088843709941c480350436020c1e4421b8712086c259831102be0e1c839439388225d2a1c3c42d16ba0e4c1c681132cda094c2bb90ff070e30321c9c42d077a40c42bb849f105e303489e838791da03aa188c42d06220e1c24f9073022610449f5438785e643c210dc265085a086c01a9745094e04c41c4904d027e41cc1c6944d2cda005c60883928437112c13280352e8a04c4b9d838711da086c826814907262f621c3c389062215dc1c39090889709940758577089604c45d98cab20e60b0c8648d0f0686353a225c577181a0524225913a835f0df40d743ef843606ba188cd4b0621099611980a907dd046609884b302be4fb41e4400d801a429a053c2e708fa013a006c0390232008c0068133082a4a8c216854d077a08cc6a58f61056e3dcc2f895db08aa177a006c0230072117c08c80a71f3e10b42a68239006201ec3e6941b24c200343eb943f025e40e2006c031047201ec3e6885b24c21f5445b8819085a15346e08dbf1b7a36ec0ea92411ee63d8400693c1049a0994a8180971e3e04fc09781532fa1117e08c83f3042203ac192857718bd046601c94310232117c119824b07ce32ca22fc0392862008c22f8031046601ec3e6885b08c34904848445f9a963fe21fac0eb07e91166a188f9e881f15dc075943104660fd61258cc4823300e4a188f9f2d92428201cc039211600e408c90ac8307003c8f6994b2c9a488c80b809b03050f3e06c844286a7000493f41198046146c08c418387ce085cc8e412788ba529492041198072428a02bd4f9241d00e60118353079e116401c805722425aa4438926104660464b668f5682334484b54887124c221cc400800f23526644c8991c70012000447691c31caa501202bc41f0466015c7ab802b03e2003c8d4956d007607ec8e3951d32aa470a02bc233001e46a401a809b23222fbc4398879265a200440c81bf2386536c47681e914c2471a01cc023079e116402b8119001e0fd45d1887110ce498424d841f0072049a08cc1830a42084408c81f10aa231da0c1c183174621c4007849b083e0fd447681278016049c89443f5883e02141b0d3df231d060e5d18873100221c4075849b0a42107c0058183058a181421981fd029215441998d8e858b44a48ea81d1b22608cc1fa4183974621cc400800f083e02149ef840f3225046610880eb06c1015e1e78023174621d43e4800f08b20d4c0c1811900462e8c438849b083e002c433926100ae00e40e88f5c8073126c290841f0c0a4e3c2ce8433049a19545db874100720b1208cd6551ea5015e5d188710936107c00592610a42084402b80eb0c0a0464219836103e200ec63e8c7713120254c20824d0c1a196c22b8787190d115ea9091d686c3033c7ad4119801e04647a9418389362e8c438809b1222610420f800b03061144476908c830717cc2fa852115ae2e8c439939f01d62b6c3068ae103061cec3c387a10d5e2b8c56086cd06c2115c3a288e51c26222222dd96d32251166afd83ce88571cec57043cfa10610ac1e792a31ed9113eab38310875f02ac192821101d60eba215d0730766008a1e7d083213a113c1a98023079e026c839849b077a0cac47690a508565e6a227d09d089e42421d9c45d2ade22141d943cfa0e60f3c826444f889e008a1cec043084a0e72227c043084a41cc38e839da482014ca76863686a70d4c1ce844f08a1114e0078fe888a3003c840444f86a6008c1ce8453001e))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc0e0403da31e3f7c9d496d880474184011809b01b600f2038c3df2896076201ed0a700da008ca18909d2862085c2a5809b006a00f46fd804b08620664038809300930f9ca6d8049284a1d4c1d285cd0f65024ecdb81172862085c839809b012646ec8dc8ad5277e2c842b88d808127428c81c90a10e3a12740494071809610c40cc8dfb0a96026c01a812d321e12b40ab88bf1a3e56fc0a981ab33660c249ac874d0f121e3c03880eb07ce4932038c6c90d3e16942b2403d822e50c410b90730a96026c01a803d336e05140ba91bb1d323a5487291a7046e1c742148043093a0efcaec80af237a17bc21a874f1d3a19540f2826724be01c20bac54b007a66dc0ba870d0a9600f48519039093a5f620bad07321461c746c3414581360fa4562403d825a643c2568157007a4dfa011c02320c103161f38b15028a5092011cf9f004601b40628e3b01ed03160629072828b11e423b859b0289031611a80c4828b16849ac81750519045e22e908281ef41cc11a801d03c5008e0119060815f1c741df849d2b2220b442e887f058d008e0118f9e812b59d4671409388ba15bc19040718092172c2e78af70125008e85390a300da008c11c907300e242942f88253085e07ac04a80011aca4d543ea834b0c4d01c611c854b00fa1f5428c8819116e4294129964711de01c413a40478942055cc808e31007b0344c034023a146011c036802320e600f4476817c807b23b411c806d117e00f408b88cd21f900f6476951f081e4802011c0af004600f2057d073117e12aa011c239117e1d3c2a58485086a008c75791dd10860904a9c81590c0a07949fb8144807b41cc11c854b007a08e445f91a7015e439201ecc470f9a233401e91e0815f045c0114047a0e608d425a806d117e03dc03e87d51032152c21a80af049a10649d6830e80471d3c2a58429004601f409f87cd008e230a0f5c253046a1f6c3f0932d1032591c1a5827483c74294848887d210502be30280af274101b6006806d029f026c06d40e7801e400a036c1e301ce003400e814f03d63e6c7d183bd0c16386c7d48bef1baa3eac4388cd70a9a04bc1ee8f9307ce5c3c0368f9c83d7039c0a781e3042e64646ad83e707d9078e0738f9701ce3e6c073814f001a0074c5581ef03c607ac5aa901c83d71cc4209854d1c62149c21d887124c23ea4a858f9283c7039c0a7800d003a62ac0f5902103c6404a0f5c00d01ce053c00e98ab03d507be5ab902883d73ea47d085272c2a0004b3441e3861a58520a7c0e71f3d0416007961522e1039e006814f01ce078c836905d003a041420f81ea83c7039c0a7800d003a078c9a0802f17060eaa0f1c00d003a00c40f18ca103d6653c91a41058a9a328408241eb8a9a04120f1c00d083e149cbf6843b045a21cc54387311601039e0a7800d003a078c073918922ce5c0c8be41e3829e003400e81e3210e00c40f584212c2a42a20f5d6e5243d078e0a781e317de21cca0d90852cba41ba0f1d9c9029f00348539061029e078c2a68731335e07ac0fd81ef236d07ee129854d08261cc471899af0c1607bc57690e519ae043c1a78d6083df17fc2a68731335e530c1a784c11c3e35d20f5c54d08261cc4718801d241646f476290ff19ae043c24741e383c646dc16791fe83c7420c84e845d0a3e126c11884c5024641ca0d7c1f3029656320a7c01d214a094c9ae90a0807f36b486090b9077a1084b26929d1c4a1f543e681ef03d6148445b92611da649fcab18253007e053c27784f5106220b432288a10bed066eb1d95ec831f00c40f1418d84aa42120c3d0ff17fa482a0b1c23110f904467fc92812015008e9d2807c801b008c006906881db00b4a984097885a149424d8ed7012e21fc2f89952812f052424d8ed7024221fc443926110ce654c3ff952f290e025c28085f502f20104b07836b0715008e011800d20ba5d3c83040e7a0ba04448314039801e417a012c41f08b50066125857701d62df200bd7a3188d0036006908b001a00e400b8025003202ac0d780ec8033066c00b800d001e00e401284150032039c0cd8017001a008c01c8025082a55742a6800f1ea63c6c15b849f02c63d72073c19b002e00340078039004a105407380199ebe41fc8d9823708ae07c400c956d23b5039e01c8025082a1534718870d0336005c006800f070a55746db8f53042a0adc7ae40258046003400b819b01ce00947de81031dd5009618e802482c7149c51b97c881cf005c006819b0072008c1f5908e8113206445b926103a9009682480e720dd005e0cd800f00720224a188415001a008c1c2801702be0b8c0768bd301062d7401281632862107c293843f10e221ec93087ff2ac644a4877974b2331058e30288ed08662e040758499181a0ccc29796a903fa21c2012c085231e044c87140178336003c0448039286200340118187002e44ac19391da802f00d4ba284a70262513400b943100ba0094864816305ca0e041bc837d2b8208ac05b93cf0e5e431c35c87ac804b50c400780352e8a129c098818726e2017420a841f2e7a1cfc10f80b706b610dc0c6851d087e0094439887910e2200445b9261083e0d74162418d8262129c20a8c9105d613920c3c6052d3e4202044c19b001a00e4011808904c903b60af82e3150502261c2824b041a26a40fd808905023ec47fa849f0296) (q (ReplayFast.packedGroup 6 0x3e6c2468048807f025401f8fa080fb14b403e403f8092008c0b181450cda16c400780cf007d05160a28095006242bc8568e271c4604ea0a2c1630092003c04a801d11da47b4211814482c7012404a80db884615aa04ac04901b6025400e83471f51025606d8049012a053e7d48fa71b9e0cea04ac0db00920fb447684231f4e3e9421e856f10e64cb4bde8f98807f00740248095007d04ee11c806500f503de931956281b7602c0244089849603ac65640498092026c01a94cf0112420a063c577057d022684e9073045e2a6485140798cfa007433d40658faa02243e64049a1063e7c1188b032cb500f662387d110a600f41774047808e64e4024403d8aee015a011c079007a008c00d8431076200f40a780c700ca036c7e6999b1fa5036e032905d00ca008c0ed80c780ca418203fc52906c9019603c803d0046006c21883b1007a053c011807f007a007403282711f36031c7d0406580ca033c100407f80f200f4011801b08620ec401e814f1f3e036c03f802281b7068401e407980f200e403c906080ff094c8398293046a36e440a8813283649841a9807e80f300f400e802300f2036ca1880f707da094c0079071071e0a8c840411984a6108c007943102323f7c6c58db88233094c211840b1cd103de0079431200646848d882352ffd01e601e801d0046036c007814f00f23fec8018fe9018f0cfcaee4079801e01e48498253001e031caee40db81b63e7c07b803c81c700cc8f2845d2b01036e0a7803c8093011ca7c91bc808f46e48f08163242100f601e804920d100f6011804701b6012401e8023008e50c4211853f087221cca0d999b030501260238023007a012406dd43101361d8c16a842a809350c404d832b063e003c3b1873b00922b8438b919c808f011c834803d008e036c76d8fcc81b700f4011853f01a3108c67b4047808e422c023803d1f4e008c018853f03bd033e1189820815f62d4bfe407d857a10fa031c00f097d011e01e802300c6465c03e80471fba377c0078fe911da3fd455d9848808f01f4031803d001e011c8c783e711da0d5c8cc404780fa018c8cb804680fb018c837803d00c6465c0118717071e108c29f843f10e621e4996881910da186413b87810b724222031d5fb0079011e011871700c61c5c1c787630496083403e8ccf194e011cb498375034a2bfa031c0230ec61cec031407d849608346678ca725de581498c8336807b4184851803d0136008ca18876320e61cecc18403d807a428a036c7cd24c21f5445b88191c3a38840ea8118807b00f47cf40478a92129c09781572e76011c476843131b1011e09781572e7664042538549008e034438094470a2500f601190730e2e08dc1c7803d095601f43ea85191032210430c835904ed00f683980230e2e0e3c01e9083004641cc38b8237071e1d8c15180ad04a615bc0318b0b023204bc253815320e61d8c23f806d02ae1524b14973b0a2a1c1ca23406d846e311c3e6885b08c2427a031c24b199d00f601187630e760a4c57084d11779008e01e80230136036ca18809b21621cec85f8049b2662b82011c03d0136036c036854b007a026c01a80631bf6012c21881990092008c01e943101e2085c04d8ad2804701b401e806301c650c410b80230a96026c09d8ad715a602bc8e291c30922124c56f8a670b0601a435b80ce827700f4a18821701362b4c195982481c7012c218809b006a5094b20806f01c607741074063804600f4a18809b042e003c840800f305e2b4a01ec02300da00f403180959f56007404a84310762108c836813b263a094c5808dd8827748a4b6c91da812b003c8d9803108462c041d5406380c6008c01e801d00da02542188f9707620314af6887310a203c49e3905c822f45a4b6c917e818b063c8b64095801e3f3c8b08423006230cc0824079801e4262031c06d004600f400e80631f36108c7d48079061a584a03cc4550ac66462031c06d007a008c3058e1b012a01e4218801d00c501e602584310332152c062406380c64c74439941b211a094cbf48dd9000208b403c810f03a60632031cc330062152c211811704a657b4b2296e3306a21cc43c822d0ace04fca0d88b7256a18acb0885170f121e0c0878741104a06ac0d4864500c6224a08bc0312ffa08d483e409580460fb4011803d00da00740078423263a025412980c79bb208d48384095801e46c40189615186647ba01ec03d20d200f40118f97012a41ac92d905c812b00e4476905d02d2419a01ec023007a3e9c8458093884607da01ec023007a3eac1b6908e807b01b4011803d018e02547f68423001e3fa4218843d10f221c445b926101263fd447795630e822c6204acfa109420fb4218967307da10c40258117326a3e941f388ed012a0f8208bc24d04a607147d440c78046003c036803d06da421484084a1086259cc02581990a96045c1f38b1511da0d5c1f0847908ee3a9c2d0859b018d045e75d9088818f4d641a080c729dd024e21a874f10861814288865a807b008c036803d217e12d4c8b82170a9604ea01ec03d1f560b34847403d80da008c01e8093022d04ee2998d7c822f10c42a58117095a055c45f851708461d0421e8fa910f222dc4774117896a04ec96a8116812708e41668255266601f201ec00f007a024c7ce414585c246a208bc533175902be2998ad68127) (ReplayFast.packedGroup 6 0x465438e823d048651f4cc4825f1556494c07e873a815b0114044802a813317fcb6a402b805602648af912881335484c9f80852fee4492047c01d21150226096947e808b01147cd4083aa425fdc7f84045808a02247a44045808a108404184070052457c88a4083811e10842038082812b09140e74083884200a4a909195048a19bc041853901270954b80408380525c8404196da811f0224b5d907a808b011400e808923310116022907b01134ccc736408390e221d493087c930da38ca040d52123a501ee11f8e4a80db15dc075806d16b6020c540406d81d615dc5e84059af16094c457881b27fd012638e85772ade5f6442b83f92e7d00363b18667001900fe090852502922c14cc8403d801e3fea011c43106c500160248059000a008c01f9431007a01b433681bb01e22d62036c03f2862026c01a8059000a008c040905b00da012c47683e729b6590433c833d040617242ea80e101e2085cc1f86d907e24d64344869520d21cf42bb8d071b060d146a2406d800a00f401f943100da01ec8c1918100ff09b4bb3407b8066416c18b91fa80db001482d803f286201642d8802300a218d4333906d0e7601b407882171abe3a1c2e385dd0bc2360c6c28d8918de0bfc07a40798846573c04c406d8e2e1c648c0403f800a00fc7cb406384765ff202cc00500c601647e6809b006a533c002806322c601647e6943122ca108c14a905b22d61c7413687650c31018e03194d1000a01647cb4065884615bc341406380b2001403194311f2d018e01e800516aa416c8c5831722fd016601f8049800a417201fc55b007b00148304007893e052c0034019883e328200bc235047241ea005cf991f46149c0c04005807e50c40118005002e00f400c804900163fd402c8e3b0cda3fbc1508ff680b300f4002803f2862002c7fa80170846377c011867921161bac3b182d88017001400b803d007e008ca188019001638ec9a080490cda2eecc5a807b283621cc21f979700ae50c4c5a807b0faa20641298275071e423a005c023007e50c40028017007a0064024867928621bac845824b0ec60f9c0259431010262d403d937d00161284218967303322c54a1284790b8a17242d082ed26b2497c18c82c90d8e2bba005c7cd24c21f5445b85190846015c005978711de558c27c816080af149c8e74049804600fca188005002e00f400c80790cee153439884131c7638c49a08bbb00923fd47d88ff11fde094c0d740499706390a00cc00f1fd246c47458e8f2c9a094c00c823132721f548d688190cda09d460d91b2807b005c002803f004600f4024805700b20f9c3368e3b2862108c7d482531f5601f47d14059807e005c01e94310ae9015e01f8005002e00f402494310046018c3369431001e400c08c9004809350c40a74047825e0ca4b0d94e8807b156c00bc0172105006684580652c99005e002803f0046005c00c803d286219b4808900f04a6011c1f38e3b201241cc6dc881310ce21a403f4047a01e094c7fc91e520e61f8440c8db8807b50c48079771201900660118017007e001400c866d20e608d462387d5103242941298db9214d0066a188049003250c40248c470b6201b48514019988e1f4442982ef188e1f34930857707b2478a00bc005007e50c401180790cee005c8078253085e50c480581f30e6215342098e311f66044471d900920e6052c117958c802f1cc42a684131c62011c71d9073046a12ac62390a10f9a648c0c34005807e50c40118017000a003c00c88ed0cce3fa413891b2803300fca188017000a003c00e80230dd6422c31a816700f21d8c00c903f1fe2108c0f9843d10e621e4996880110321ef492c81bf04ee09cc2dd80ef049d006600b8005003a00fca1886eb015d001601f9431003a008c00b86eb211612d47f5802f1aca1f5428c8819100a00648d388ed00f246e43b181f30ae2565c0df8277000a18642fa82f1011d00667f5802f003a422c6b287cd10b649843ea884110321464932956b049a04fc00c8667237e007483993a10e2e0e3c18d8619038609da00cc079108649048db4017803a00fca18803d11da005c02c8018802f00fc00e803d11da005ca188056807b007401f94310112428c007803c811357ec01f94310f763fe401985771a960f3480496b3109d015e0698088802f00fca18801700ae23b404a40598126016204ac01d01a657ecbff805996aa409202bc017001e007401f94312bf600f680080310a19005e01f801d007a23b4075802311da01e42a6843304ae0074a1880170033015c8064017849601242bb8017197a064c26d8b11092632d200bd073009215dc00c8017201600cc0f98e3506a2031a024c2330462403201ec023007e50c400e90730496034c024803d0cce0164328901080b315dc9f480ac80930074851403d87d203ac01e8b37196100fe01f809b006a533c024803f028a012c04d8035004602040b1908b02d223b41f394db2c9e19e410185c901c25094c1f83fd08621b641f8934501164d64344869500b20c2439e821d020246648c8809520ed05a60b1908b0092108c21e887310f24cb4400881920de06fc84441638092108cafd9762828b05142288048828b00fc04d8035299e012420293a90092003c21e8873273e4cb44289097060e41c2067c00f235502562118ba30936002c438403f807e))) (q (ReplayFast.packedGroup 6 0x2dc2a4812f082603345c38e3083a75c1477b41cf82ae016ca1d81570a92128401d802b038e3ba400e84131ea207266b195d68207055c02d943b020506be21881ae820700ac081803b0f763b820dec23d2ece4a3477c885704f61464c148efa8207055c02d943b00763c4401d8103030b627c7704103805600ec0ab8e3b003a040a0abc03b1e0606f40c2805b007600ac0ab81c9025a3c44a3f82231e25072678581cf1dfa0b74786415780b606f404f81c9025a055c9bf801328d9072601d81850056016c7858f110392108c0e98539087221cc9cf816b1df9074e789827b1e29073e08d8efc83930ef4be58efc837b061401d802b037a0b7cb7241c7b35a3ba20decef103771eec7bd41a9ae0a1564771418580b611bc015803b003a06120c7c1d71df5061616f81852dca3bc20c2c2b502b905f66428f8482e332147bb415d83363c4a081c00f1dda066c7b440e99bf23bd2047c1492d5205c4724405b9e0200ee015803b00b6108c047906880b7016c0c2803b005603a40ae817d005a0074081906d009a584c22a8dfd0ace104c099861b031e18843298dd1269a0054c488193860a57520c7c133032505760c2803b0056016c00e80e9020605740bec0e9007600ac016817d031e2cd20aec731005a04cc2a6815c8327091cb95418f8a4e41920c2c03b00563e5c016849682e3047482d415db00a138a074c15d005600ec02d81710156108c0be80e501d206141da842714c506162b184552d623a0a0b8c4a102665dd4a7f8455084641b4741885330d505760ae805b007600ac71d800f1f9e0214619984f271641b20aec01d007641ac02d85490942104c007803b005638ec7e78c331ac641b4439972480b7072402d41238e9e199c32a41038842107c8c440bf9fa65f3c7ed405b8076418a02ac123066100ee02a803b00b600ac0168837017e457c12495c31c1209fc33780d7009a53cc82c40bf8056642c015805b0076090c0ae80bf0206415c211802d116a02fc04297f720a50576b7682430207415405fc415026657ca02ac02b00b600ec02a943b321603a202ac02b00b600ec02a943b00b6128420a802b078a00b48af905680ab5bb4a1d98970309011620a8133267e5dd42a484a1086a4db41e181bb02b900ee01598e7008a016c015805500762d34081403b807602fc0b8866f03ae104c01d818f0826064c811418fb226064c7e540bfadda02fa0b8d01f32263f1a02ac04500b600ac02a81710076108c1f981a1055237f421e81e90ace21c49309361176e04fc1268413003a09142ff94dd0c62007c1dc9691285a31840c741a1882604aa0b8c66f03ae3eac337995080ab00ac02a8423005a635c7d340558056015405fc3ed2fee3ea2022c05b00560114b8280bf17ea03a671d8084817f108cb828413094215246b1963e808b011402d80bf01d1040600e8fa881d3003c0d08100817f011402d802b017e06a43378413084600b40e340bf8342016a022c02b005a108c45a81bd0f76011401d8423001e1eec01683bd0aee4a3461180e9109e07b40fa926102e24d845db80bf06d2096440687e71bd25fdc6ff41bdadda00aa0dbc3f3042e356202dc02b31de016c015801d038a42b202dc02b31de016a05ec431034d016e01581bd00b62d34855408f8aee37f202dc05b011e02f20d3c4170042113415c83b6817b108c01d802d077a584c21e8dfd05520614438856703ea07b40db92610f6e111c05e84671d9a0a5c8a2408f80b65bb4c9f914680b7027c0e2805b011e069a02dc09f215a5444337812d00b50716b73928c837b00ac0de801d2e0a07140e4d8ef005507160de801d005600b401e9017084622d4bfb9014838721cc42898b0837b00acc7381bd005600b40fc41bd805606f40e0d6fb1bf106f601581bd1f4106ee20a83730c0210cc09997750a924cfc13c83c308ee0902015d05d00563c120d7d2b907bd031e0078f668107616cb80407b8a4e58aa015c07b00564214a1d80c6810308f4453407b8102020c00e807b2115069ea9092228107020400780831fd1040e80e81031f89063e0d38fb7334e407206bc66f01ad04ae398867102310206846818f005642147cd80810842003c014952105d238ec8e58527266e08ec8654081825602020c7c02b211a42147cd81af0cde06ec0eb9951031d06ee0078e3b2101063e078818f23a106be7cd812b211506ae9b284428353003c80041a78a4e40720d2c6730a8e0ea414641a188620ec47d341938e6204620c7d7ef1cd9061e29385412299060e2939350805700ac82e41818242046c818417d81ba411207ac24d2eed025e09080f5012d02b693080ac82eb003c7b44169ab4252c20b1c00f1e0d058638e823d2885053e00e8f12828b3cac6f88f18822303ec21f8873273e3c0c7868eff1dae3c42056c149022202b208cc5ff3101044631d8b96820354847ff40f58e2a0a3a078c04d20fd01166f98df7039100ae782802b008a031c07a809f01e2422c20b82fa81eb03c4121809f206e41bc11e84bb11f260f2078c12d013e090caf98087080600548c9822481df092420b81a6818f64fc82440af895a0eda015c02b1e0902b624d9952805700ac846408f882e0e54a88402b811e0114015809f001e02b433480892fee463c38e823d048666241809579155502b6022802b2a42007404f84b5015a) (q (ReplayFast.packedGroup 6 0x3c1207ccbef01ef21e443888b724c20d7207ad849064503a611b93df024222aa06ad1c71746473a02ad75d088500ae008955d00550096117911480230044afd8055004a3c42066c4350245032609884a7107e557a061d6e5244d02f638b838f0c2a09d43be85ef01e902c620a839e814b2ddc0a080f680ab003c02a80251e0d015600e8055004a3c4a02ac0bd014a030c008826b015600942ff8e3b048e015415680b1016a0decb8598910d0a120c16483b5045e09f2061c0a5017a04cc21084170bfe091ca8a8653269a009c00a80c3300a064a061c2292e16624438440bd802200941a38f0a81633cac1939076814b0294012814e814b009477080110062653a02dc01d2131015620985ff048e0ab401d80b5312100ee2ff9946804b078401d4019ac26003cc1740118076058c02a8025082a016c00c813105ee0042046d87d2519004641b802b0076016c074805500320094008841502623d44121954b011a005405296ed20f5004620a81310486552c0468027002a3bfc05280111e225bb42bb97111f09004625384150262552c00995c10486004421896d527a206642f782211e2202f42a39589192209e43978477035e0f941f985cf016102f611e96ed2f4e1c5c7c840b18a8e56243398279053e11dc3c48c3a814b129c71d813529ba0a1c0268f14804b003c01d802b004a0074064802500b600ac00e97f7014a02b659b808388460aba012c00f01d200ec01580251e96003c7768085018605d2012c0550032129c074805b007600ac01280ad016241dc2978f5108423ba40188082816300ac01d805b01d2015400c84a7004a02b405880bd1df23bdc77985f12d5221cc063d32d039d02f6015803b004a016c07480550032129c05697050163129c09a80c71de63bec0a480b10179031e0618f8505123e42061c11d033502b67728f3100621eec79a8f3708423cac09a8f390a5a1d0c061402580aa03a402d803b0056009401d8055005638ec0e34025804a02b4058c11d1dc102b69cb88732836584477040259dca38ecb824019801e0154074805b007600ac00c80ad003a02c40638f2b1e9641dc83d80252fee3d3a063c00f018e021478e840d1ec9031e77e84151dfe044c21181410866097c3028243073e089c24c831b0fde03e2058c0ad00aa04a400c40ad807603a400780b1015a3c1a058cf0301623bf205ed38b279a0432058ceff02264e5c14c8f0c815b00ac01d8055003210c405880ad1e2502c625083b68033003c074805b007600ac00c80b1017a021478e8eed32d63d9205ec01d014a3b947798ef7004a5fdc77a40b18032007402d803b0056071c052801d0199029600e97048033003c02a80e900b600ec015801902ea021478e8eed1e960354bf88f6b1eca128409a925b018d0066015803b00b603a402a80192e0a3be4b768ef6803338ec00c80bd1e550066122801902be02940588ee31dca3bcc089849f028614bc084841114fe29dc0bc84d906922a12058d7272c221f3407d81031e4e02c47914103ac221f340cd817c81f740c46428f3081933bb43dd8f66817b3c6477497f120ed02c6297842100625c9cb80405580763c2c074803b00aa02c400e8423022102c6015803b00b603a402a80b1017a3c0c21184cc817b007478840b184f60464058930e80ab00ec7898055005600ec056d6ed1e21015601d805b01d202f402a8eff082e003c2ff80ad2daa3c1a056c60b0192040c78680ad10e10156074803b0056015477880fb003a06ea07dcef11e5e3df43e1819a80ab03a401d802b00aa3cac46a8ee881df02b453c405580aa04849ea8ee080ab3b940188054817b00ec074805b017a03bc07d41199e665fdc04240fb82ba118c0ab80fb2e46051438e82da81df04e4121815d082e03bc0c281b50232055e7978f211eee05c4cad41198bfe007407d9723020621cc9cf84c70e1a0464318866f0ce20a6ca5796ff0aa61d640ab86b7034504e60ae8139021302940af8a6909660acc798410381f62e8cbe0843a817b00ec074805b005602f4231810302ba042405881570e2a4e340a2887310f221ec9cf886d0ffe132c0b5988f2061040e0ae827b020505760ae8f4d1e5e044c790415d83020ffc795410382065bb47be4103831e0ef421097cb028a40c438e845d2aad02f602d810301d200ec01588370486105c0778185002a36bc08785ff003a02f40ae4185a9ba0a1c142415d801e04240ab815d030a063e7938df11e6d0616a45814482bb126424e835b08623c72084cf4d1e5e3c847bf83910211055e79c8df11e5102f60078417048619c4c5f8119050a159c35e870d002a06d46d78585021e055c6e180bd1ec5055e2998882820703a402d803b0056040c0ab8ef103523ba20abc0310f763dec83d8f251e6a127429d95df04d210847c7827b1f19040e7d68ee1003a0572074c15700b650ec015803b00b6055c0c2810301d25c1477040e9894e04bca7f80e9003a06f401982d70ae65bbc7c840e99bf2063c07441bd8ada3bca0c2c15700b650ec01d8f03020600ec01581bd0309073e11e9842837b1eecba78ef2831f19bc0c74185805600ec02d81570206061477b8ee3082606f40958efa837b007477c8ef3083e14b421c887110ce58aa0c2c185065e37e2081c15700b600ec01581cf0206587405b9705019b06f40e940b7b202) (ReplayFast.packedGroup 6 0x1f4008406f80e201ac21180332c2a01ba038c01f00220014888406f803e01bc80b801f002201442b0406f803e004482a94311f4d01ae00f908a80cb094cab1816f04e9008e3a88204803f008c721801e804708fc00fc06500de007c011842300d614bc0a49913087e0024000887310e221ec996880110a2498443387ff172e01c411985772e72072cab783f904de05ec0c54071a0b615dc13681cd0c320d441a2817880d70044032806b11da01bc00f8023000a01c4afd911280e30194037801f2dda008a035c01100de0014042801f084614bc0328cf70047004422888ed0846008c297843f211a108c07b905c8047108c0088005220a03e4894401f803e01bc032806b038a41dc2118011000a459c891826d00460e3400791c12356012c47683e7239e094c07a966d0b1604fc17183e3094e04c49a2810680df0044035809d00ca00d4437801f084601bc04b80b100e2067c0424071802250c400797610022027401a886f041201c2058c0970022027401a886f0412003c68d91f4812f5bb4037c06f0022027401a886f32224202037c011013a00d443780ce80db168412d81e680d7007c7d1974f1f35019600f806500de5d3c0358011000a02e48c2914b1daa003c119833b23e248b4036921b004641da036c60522965a7c83b815f2206367c089806c80d702e483c80b1017202ec0359053215638ac7178096817702e401980bb2dca486a05dc0b10172452c008809d006a10549b8808b20ee057c6cf8377045a01b205cc56f010502c6ba7801120ee50c4bdd90a880df01bcba7806480df019400f84232ea64072032c01f00de0192046c80107ed01be0378bef10e6200404680b103a24652058cbef10f22064bc881f32111023643c881910e62004996801104d6001489281bf222901be008826b000a448c8e58541046607cc9bb838d20ed019600f8f9b00de108c043843910e64cb40329084810f14cc29391c080df4174035d8f50021008e29d80e8803f021c011801f00d6666c0374087810e007c0358011080a012c21888ed07ce0f84211858b087a21e445b8335215d021e00f802300d601bc040d99b20c501be0438011000a14cc82e808100de012c21888ed07ce0f842c5842327be10fc43c88b7066a4662040c011010a012c21888ed07ce108c1f09129087e162c0404087802200148b29363001e46a4025843111da0f9c1f091c70b16490c040d6f9066901be007842306c101ae037801f3336036a011c081333600440118035013a01ac43782090102007c007919d044601c668d91ee80d70204011801f00d601c407585770022027410b845d15a101c6946885310ea4e5c827406b81d602042bb801f00d6085c299845d1af6152c678406b8046020400f808d20ea004401a804b13860b0c218819901d615dc04e8243010e022c096840100d601c42a5819d0e7633fc64a8ca5068a3322038c1ff0862012c0cc826b042602b4034925f08e601c2056c431009606641358213298e06b428983a108f20812035c401138609ac109806b01c2065c0ca817f053a66cc28980b90175023604080eb0aee0044011809d07d22b2203cc53900f10206011806f0022027401a886f08a101be00f806e80e70a0c824406fa10a65c49968065a112058483740239f36008c00f802b01a1008e7cd801f00460044050800f315e085c9468ac510a60f9c43a84232c663fea011cf9b003e62bc0328fa4803f128401184350162007a02ec0eb166e2a9200fc0110046007c7cd805d11da02b202ecf9b011a0212011c01f00ba01bc011908d2bf602348894023adda0044039808108620f9c58a94250b16039c01140f58842094c19a88b9116e206c3f1887904ea2a8cab140e784a6611a011c4310be2108420a84a120b6441411e8541248621cc43c932d116e6124bc3863f20da1c343a085472b12008c9c982d10262319473f81728103003c136918f001e3a2c8b080850a82110c55d80f480e701cc1c2808104a61084af698cd2ebe611c43c85b510324ffc8ca40818666393c17c4073a0b6633c8b4406f803e01bcb768f9a80bb0044c7a801f00ba01be7e4808d1fe90176037801f2dda00440258431033201749b28fdd00e6490c11e83e7162a21cca128479265a1684bc398490e1a06947fb4073a6ca40fc0408fdc80df0044c7a811908a608f4bb380e6803f01bc008810d11da0014a1880eb04f6048459b9539009610c40cc826b0426007c03983a7052235bc94b85a707b60bb40ac943280e754e40258431033209ac1098549014201cc0ff820524be0cb2039c25f0c0a54e40258431033209ac10980a1054a01cc92f85a7285101ce218854900e606b40dc96391875007e0258431033209ac1099427003e00540d989c324be098c1764121a07e3f747fb823d08461c5c090406f80220014086804b0862066413582130a9250c405084a10846048c1f3820924de01bca1280270b16168403a83a102b659cc9c987412ab20dfc7cc829d045a08ac2f781330aee523a099cff51fee5d1cc244123802250c47d2801128623e6411e8f9b1f5200ccba84121af5a110208cc00f1fbd04462998150821b003c00894311f39042643c88711032498412995632cca050486d4103848a00440508671317e56e42b381e92f6d03ee7e78fdf04a65992015c5330a823f02008c0110056)))) (q (q (ReplayFast.packedGroup 6 0x19bc01e83e72da20044104804b0042005c122866f07ce17acaaa802b003e006c2a898af02c900f6ccd803c80ab00942b680250022005caaa82452df6020c2b395410cde3e92012c025005e002c2a0803ba6fa08ec8374025802201bc00b401b802208241f3804b002e182c70d8431162a0f8423c84770b360ea417686e50bda0c540c4400b8016006c2ad800b0ada006a010c1b300d9007e1d1825d053d006e8248011000a002c00d85b11bf2004400280a1002e19bc017800f00225ff4566823b07ce463a00dc011000a002c00d931d10e6214400f8031294237e200fd31d10e6506c00b801d1cda466200dc00b0036007cb7d80111bf2001200fc01f010e00bc211818d2e01007e00880050382108c00f8021087e21e4436802f26fa08ec116970100ee005c2ff841300220014050801d0eaa41dc83f80f1232a011c3a186dd0eb21de4572870d172618c2010c02f00c65e5a00fc01708260044095800480370044002800b003e070400d802f084600842998092804300bc8e4853f26fa08ec8c8401b8022001400b8671075a152cc0c801a803f002c21180170942152400f8e3b002e104c00880050142003c03b83e92cde072456782e90dba46ca00fc549002e12840088005014219c41d688d9005e3834adc401b802e004400282450142182c70d94968017006c00f800b00420154873802500665fd4b8340258022021401d83e70846005c00e912922464414129807d225619b401282471965015600f800b0036008401d9051002e004401a85ff048e545405a836f021e40c42819058807700ec03496fb20a500ee00b801d2252449489191050a4e07cc129802500a9008600d801f0016021400b801d00223ef47e48fc31f7202a429396fb17de094c7e283e7057a2b343368fca8037007c0058011002e55547de80331f86108c29380ad0872104c439885129560f34c468fc48017002c0108011002e0014aaa807100360f9c3378217315e356a00dc4230022005c0029555001601c40c1843910e62144c56400b8022005c00295550826002c337801b00b9002e0088017000a555400e803b1fea4084813803305ae40bc00b8011000a555400e87310ce20eb42a687b10f6a52ec185800a8077004400b80052aaa00ec209812b0066018406099a12051018680e9023303e52aa01dc011002e0014aaa8ff11fde2fbc438886710f221b40088017000a55547f78527082600742ff824502563fdc00d87430dba58ac3bc877f1f621c3409780470c623f743ac8b9306962f02010c011002e0014aaa8423003a008401d80791fe900ee0088017000a55540108183084600ec01981c3087100ee7f48fed07a63fba010c011000a005c00e8437004219bc00d801708260044aaa860b1c36035c0958e028043008400b841300220014aaa812b00663eac7d182d732223ffa010c017003a10dc00880052aaa182c70d8de51fd23fbc06b8011002e0014aaa801d1fea104c7f894b110c621843de888b06be040c2538ff700f63ec200fc4230022007c0258431033201841f38b1507c211dc039809d00ea02b421180170c16386c20b802125fa0044aaa8247034e00eccc185c925a600ccb0a96e3221644641178a9a80eb005c3058e1b003a00448948fbd224200d420b82472a2a0edccc1810f093244aca45911480e710c4008804b07ce0f842d08199002e182c70d8005014208243378075074209741524061803e108c030809d062601ca034c017003a01a2058c4170bfe5454b6a8136815b5d847e04073813a007c03080171f7a448420b85ff2daa01ca04ec06b003d01a65aa915480c301ac03880330022005c00295550142108c10b98af0796214c43a84390a3a044433883ad1ab66144050806900c203fc05640718022005c002806faaaa3e6a035ce3b002d007e042801f00d601bc0384079802e007405940718022001400b9555315e09140088005042e005c33782092aaa02841aa82a7040e32dc0888f99315235f4684819d069a2e92037c01f0022005c00295551baa01ba035c011000a005c00f866f0412555405084230c16386c6f28fe91a2201c47f6963310e2216c1ea846b048a53341aa8207049a097412d806b24be50dc176813f2ca101c60088005002e55546f2806f802e104c00880050cde0824050860b1c36091405b94cd050a081c12e825b002a50da035cd111fda01e47fb401f802e007400880052aaa007c211806b2ec2526c80a406b8022001400b955500de01ac7ce406f8022001400b9555020101ae0088005002e5554211806b02d23e92035c53f002e104c00880052aaa01760958faa803f004400b80052aaa114a00bc42300e2007c035806f002e619200fc01f20f602742118071002201bc135800500ba061c21f8879103202c4476841d2cc9017600f907b013a01c4008806b00de02c4476805d0066030c12980b99d0a599202ec09d086202c402e8071082a12841ad85ef086200441f394250b16108c00f806f272e21e445b84e911da42f2058c01f00d62d5485d405d802201ac037826b000a02a4069824b00ba0f9c54f409d803e112204bd745043e5cf2038c01f002201bc135800520a901be00f906900d65c1400f906900de4e5c007887310a201c4035801f00223e9c01a809d0066528443790ba80e3007c84b406f80d601c4b82806e80fb) (q (ReplayFast.packedGroup 6 0x59c03b80b9014211742f8871d0aee55bc11e8616811b090c04080eb018a01ca03fc167003d01b63b1806c809308f4024400d803a0032038d8971e21001e2168006809b13ac026406d8c6a037a029c42500a5018e1de83fa80c3005c049806300da04ea015c0050041007e00f800f003201bc22e93c710b24e8c060816c803f007c01580c3004100ae00f80050021007e00f85b10056011e6fc806e803f011c00f806120ce376c7874061803e011c01580710052018400b4071b2723c02030c1f115b9011e00f800520a600ac82294f900e1007e00f802b00fe011c03080a1015e0cbc0384047894e04bc0d8809d014208ec09784a729fe18d403780650ae60bbc08a86dd10ae21b42ff8245016e011c03587590a521d0c64d83430efd01fe0158067ae0a01ba00fc01f005501866fc9124803f0274050823b017e007a013c0730f76026200fc11500dd006e05c8013801e006c00f842f02ce00b400980ab2abe03240138060802700b42178131082a552c00980270e7e018609f9485004100b606e802080370004c7a80350036028400b802d02625454049402d871a094c05a809300ba091c2ff809106de150c032401bb1ea00d400d80a1002e17c412993ff018e205200dc0a1085e1054046826d04a60e34240966d00fa04fc0a4814100f2018404b801a803f10bc037802100ba0374016801e801300840bb806a8003033c0b38001042202ec1f982c08003033c000809d014210bc0b3801704a607cc11796652a3a563440a80090282200493880cb00c10006067809d0c6a19dc075807f000207cc040857315b635bc0338c7c80ff023c03f808c819f63d404e806f169a0082062c23d07e612da00fc141290900060f98233003e0004165401f83e6094c119801e81730064015c0110056003c01080b92b86030a05cc0210172027c061cddb002d02e6010937b0ca6009c1168ddb2876023c04685f10172523a005c00b160503060058292817f002c25540bb80160c9205cc00b06e102d600593e68167002ccdb40af80165cca056c00b1b7502860059072813b002c85040998016483a049c00b2145023e005917a811b002c8b1408780164802042c00b1edd020e0058f548103002c8dd407d8016469a03dc00b236901e600591b680eb002c8df4073801646e2038c00b223d01be005908280db002c710406b8016427a034c00b2149019600590a680c7002c70e40618016439202ec00b2071016e0058f1e80af002c7b840558016424201ec00b1ec100ee0058f6c8073002c79f4033801636fa015c00b08b1009600594311e1100860058f08803f0b2c1398009011a205200dc43109420d6a00cc00b2139005e00590608023002c826400f9f3e002e00780110032006c00581670846439c00f80170066108c0104017802e00748e391cf01aa052443d87ff269e4662007c00f0022006400d8017003a1234062400f801e00cc21180110032008600b801d2c2a42ba007c0110032002c0078017003a471c7fa91b11be210c405790ee803f005c00e91832ec245b2008c011004a006400d800b091a108c00b801d011e4622008c0250032006c005801f00562d5401c800b08460094019801b2dc6159c00b80110bfe091c01083388073059c00b801d002202a42a0805d204d00ae005801b003200940158167002e00747fa91cf00ae05248cc821b019643ba015c14d002d00861f38020804b006400b8e3b003f003c02d80168033006c00581670846004400f801900ee02a401280312df600e4082854100aa045a012c019003e006c0058423005e00e4aef91648033007c00d800b02ce108c012801921ce10fc43c881900c2020200cc0170056002c00d801f004a00ec2ff8017082e00cc21185412c2a10e443892612ac6050400c96d5207500662118033003100ae005801b003e00940b38423002202a4015803d087e21cc42898ad00ab0f9c222801680775bec0198017003a02fc00b8417084604142ff96d508620edc008804b033215040b3860b1c3658548bf90d307ce069c3368b150282155c2858bf8804b007c00d800b02ce0094873803b04a6108c21f832710f22064169403b884645940779166804b002c00d801f004a11447cd80170bfe105cb6a800b272e21c493082b12ac50096007801722ca3f348b08df1082e0264866401f8036007c2ad80248073139cb2682310faa1f3440c926100c90096005803b004a094c19380b920ed0096008800b0036007c01d802500aa00e41f380628043059c00b85412dc6159c145802080c7005c008803502ce17fc1239515299e0dbc98c8555084e41b42a28d4080ab108c2a0843f10f2206402a806184a60c9c1694055adf6419a012c03b0016007cb7d801b02ce00440548541004a015402ec3e70576005a02ad01d064e3f5a01dc0170036002c01d8e3b0073005c00781670846091c05a80390a82042421f403b802e38ec012c01b0016003c211843d10f2206407d4021876a109c2aa8d40803f002c00f8541005e00ea00fc01b0016007c2a080170042110c123801702ce02d4171887124c2558c82e402182ce3f340d580d91fdd007e03584508037006c2b680248037004400b955500360074012800b084601e4209854101064c3c2b3952d204d006e012856d002e0044aaa802500aa002c2118167005610fc4398851315a) (ReplayFast.packedGroup 5 0x34066801e801b00a400b8d650faa21b440c85190472003400fc0bd00c9004e008800f2e0a02043028013151a009c3e686692fee216c03e92412cfe10d403c4011802200ac004401180ce003a004c01100360074000806900de007c00480212546024a00fc01f042e002413580190126002c29b819100ba00c4017809d009a0e6c201805f0aae01941cb83b51a8500c62b7830310ae1464bde80a0805f0154476809c803f007c00484150c0a0dcc050806b0a560524017821b00b900be179995d00a9007e004826b003e085c01780a301ca0b7c018803f00e2023a01fcd650fa21f245fd802080633b849fd8fa0805f003c01688ed005e42b4a829096805f08e4bfd8018803f002400f8021001e011c049401f807e10d4250800904d600bc47680550152003c04980311aca03cc00f87cd00ca0e6c46d839709ae02bc7da403f801200fc0208fa3216a3c34023c239078d01060768020807f002402088ed007d0106007809300d620e402a403f801200be007802d81265b2404e4009802e006c016802f025200b401798f5007e0024050403f82620bf2004c0b5001100b600b801900de00b4017801b012614dc22e8d3f013a0c0c42a928f28aa0282016c01900024fec789803f08ba14dc0728217005a154459f403f88ba14dc0728217005a00fa017c02f001d00fe59f827b0aad00be0379705002d007e02a952700b9006e000806880272a34a0e8a8a800301fc00080770026006c00c4001805e01bc00780a500ba00bc00d800f00de000400f85ff003202840578413046a584443e87cd00aa4984b6a999100d5006e01780a1007e01ac020801f003601bc22e84b5042e018401a80010162038c02a404180de006c00f84b5042e1174007811f027a02a45394001812600bc0378059008e00042d880a10be2094c217838d046e12049ff966d102a204c0a48147265a498443486153092549493f930911de15a4020874727321652023c019008e00ba030c0ab01ca00b45324059801e01bc00d803100c1013603594990031011e02c80a0805f005c00dc02f008e006a017c02f003601fc0379883003100be048802f1c76068400d807f009a15cc698811d0141013600f85550b6201fc31a807900ea14ac0a4806d0dba1d0c0268287012a52ec6cd8c0b19564baa017c01b005e015400d801f29622174a0d80a1015e1f3a048c01b2e0a330c845408fb04a299200dc08f00fe006c9fd806e811f01bc010800f00361174aaa96d3021e0284024809280ff007c008401b8036006200fc07f003e023c0379793002d01fe015801f80fe059c237801e811f059c05c8077003d01fe03f806f0126))) (q (ReplayFast.packedGroup 4 0x20dc0228089003202cc037800b00910006037800d0002000c0028007a546005a002c0090cd2027c002947d0486662400a808b24a611a2002c0890011000e000805107e6000c002800100a2003405080eb011a002c2bb81b6800b000402883f3001a000ca1d8008800703ac10880bb18be15dc2b880728003003400080210012001404d8d348003000c00880010026020c0428033015a00ec02d805708ba10b424d851f02960c0c2b78063109e21542f985f524c21fac433928f09fe140431b8de102d611b432e871b07a2001a009c009000a003405080130e3a51f412f824327ea494c07e854f240e1cec11e8cc08027003400480050142021c03d856f048603ac10b800b047a32d2001c011001a01dc0048013003e020c0428033015a00ec01e80430005007e096947f0009004e004800d0022004c01d808501060ecc0504013886604b4002990f013637ec01a804b0802100c0cc89c302a60984009854f02aa0bb42d3804f014e197c965810a802719aca2e80230cb5004600680250011003e00280388007117400481670936049c1ce99a900a664a4920847100061c7438d8713024a17cc42e83c10fe61a02006c06f0126004400780130c0a00a400b82391aca00b4b2d80370faa1f3424984890a322064436885b14e20154219859d0142) (q (ReplayFast.packedGroup 1 0x1c03780a100161c74002805d0112005a005c837008a0062003c26b000e01ba002c49d02365f5a001c009000609ac015400380120034000800f0142) (ReplayFast.packedGroup 0 0xd801d0126000c000800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38973 : (runProg 6 (evenMask 217) (s38973,get4 s38973 0) p38973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h18 h36 h38 h44 h56 h71 h74 h85 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7006,(R u1 Z3 1)⟩,⟨Z1022,Z4552,(R Z7804 u104 104),Z1022⟩,⟨(R u101 Z1891 101),Z5292,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),Z6098,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z285,Z3743,(R (R (R Z7248 u10 10) u74 74) u98 98),Z285⟩,⟨Z1234,(R Z4778 u8 8),Z1234,Z1234⟩,⟨(R Z2221 u108 108),(R Z5408 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6512 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z654,(R Z4004 u8 8),Z7384,Z654⟩,⟨(R u27 Z1404 27),Z4932,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,(R Z5604 u56 56),Z2406,Z2406⟩,⟨(R u121 Z3138 121),(R (R Z6752 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z805,Z4284,Z7675,Z805⟩,⟨(R u91 Z1598 91),Z5100,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u82 82),(R Z5803 u56 56),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3290 u56 56),Z6874,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7029,(R u65 Z32 65)⟩,⟨(R u85 Z1083 85),Z4616,Z7836,(R u85 Z1083 85)⟩,⟨(R u37 Z1961 37),Z5315,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2794,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z396,Z3792,(R (R (R Z7268 u10 10) u74 74) u104 104),Z396⟩,⟨Z1250,(R Z4804 u8 8),Z1250,Z1250⟩,⟨(R u101 Z2304 101),Z5452,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R Z6554 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,Z4076,(R Z7447 u98 98),Z687⟩,⟨(R Z1469 u21 21),Z4986,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2437,(R Z5665 u36 36),Z2437,Z2437⟩,⟨Z3180,Z6773,Z3180,Z3180⟩⟩,⟨⟨Z821,Z4340,(R Z7703 u94 94),Z821⟩,⟨Z1640,(R Z5150 u36 36),Z1640,Z1640⟩,⟨Z2630,Z5854,Z2630,Z2630⟩,⟨Z3306,(R (R Z6911 u10 10) u74 74),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3603,(R (R Z7185 u10 10) u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,Z4676,Z1115,Z1115⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5351,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2829 u56 56),(R Z6251 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R (R Z7292 u10 10) u74 74),(R u27 Z522 27)⟩,⟨(R Z1330 u10 10),(R (R Z4855 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2348,Z5492,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R Z6610 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u7 Z726 7),Z4148,Z7474,(R u7 Z726 7)⟩,⟨Z1511,Z5026,Z1511,Z1511⟩,⟨(R u44 Z2453 44),(R Z5710 u36 36),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩,⟨⟨(R u18 Z896 18),Z4412,(R Z7754 u98 98),(R u18 Z896 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5191,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2676,(R Z6000 u104 104),Z2676,Z2676⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z183,Z3647,(R (R (R Z7230 u10 10) u74 74) u104 104),Z183⟩,⟨Z1181,(R Z4736 u8 8),Z1181,Z1181⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5377 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2886,Z6457,Z2886,Z2886⟩⟩,⟨⟨Z596,Z3880,(R Z7351 u94 94),Z596⟩,⟨(R u91 Z1387 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,(R Z5543 u36 36),Z2377,Z2377⟩,⟨Z3074,(R (R Z6714 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨(R Z774 u71 71),Z4232,(R Z7643 u98 98),(R Z774 u71 71)⟩,⟨(R u27 Z1560 27),Z5071,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R Z5761 u36 36),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R Z6848 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z977 91),Z4480,(R Z7772 u104 104),(R u91 Z977 91)⟩,⟨Z1814,Z5241,Z1814,Z1814⟩,⟨Z2692,(R Z6062 u98 98),Z2692,Z2692⟩,⟨Z3388,(R Z6986 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R Z7011 u104 104),(R u1 Z10 1)⟩,⟨Z1034,(R Z4568 u36 36),(R Z7808 u104 104),Z1034⟩,⟨(R u101 Z1896 101),Z5296,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6176 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3750,(R (R (R Z7253 u10 10) u74 74) u98 98),(R Z295 u69 69)⟩,⟨Z1238,(R Z4785 u8 8),Z1238,Z1238⟩,⟨(R u44 Z2227 44),Z5415,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2933 121),(R Z6528 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4020 u8 8),(R Z7426 u104 104),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),Z4945,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R Z5621 u56 56),Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,(R Z4299 u56 56),Z7680,Z809⟩,⟨Z1617,Z5120,Z1617,Z1617⟩,⟨(R (R Z2593 u82 82) u98 98),Z5814,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3294,Z6878,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7033,(R u1 Z36 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4632,Z7842,(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5323 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2800,(R (R Z6214 u10 10) u74 74),Z2800,Z2800⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3813,(R (R Z7278 u10 10) u74 74),(R (R Z403 u71 71) u104 104)⟩,⟨Z1254,(R Z4810 u8 8),Z1254,Z1254⟩,⟨(R u101 Z2313 101),Z5461,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),(R Z6564 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z696 u10 10),Z4092,(R Z7451 u98 98),(R Z696 u10 10)⟩,⟨(R u85 Z1493 85),Z4995,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2441 44),Z5688,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3187,Z6778,Z3187,Z3187⟩⟩,⟨⟨Z826,(R Z4355 u56 56),(R Z7735 u98 98),Z826⟩,⟨Z1650,Z5170,Z1650,Z1650⟩,⟨Z2641,Z5866,Z2641,Z2641⟩,⟨Z3310,(R (R Z6915 u10 10) u74 74),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R (R Z7192 u10 10) u74 74) u98 98),(R u65 Z117 65)⟩,⟨Z1137,Z4692,Z1137,Z1137⟩,⟨(R u57 Z2083 57),Z5360,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2837,Z6270,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),Z3859,Z7301,(R u91 Z544 91)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R Z4862 u8 8) u36 36),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨(R Z2354 u38 38),Z5497,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2998,Z6654,Z2998,Z2998⟩⟩,⟨⟨(R u7 Z733 7),Z4164,Z7478,(R u7 Z733 7)⟩,⟨Z1515,Z5037,Z1515,Z1515⟩,⟨Z2465,Z5735,Z2465,Z2465⟩,⟨Z3237,(R (R Z6829 u94 94) u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u18 Z905 18),(R Z4432 u36 36),(R Z7758 u98 98),(R u18 Z905 18)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5205,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2680,Z6020,Z2680,Z2680⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z187,Z3663,(R (R Z7235 u10 10) u74 74),Z187⟩,⟨(R Z1199 u71 71),(R Z4751 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5382,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2892,Z6470,Z2892,Z2892⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3884,(R Z7357 u98 98),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),Z4905,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z5572,Z2381,Z2381⟩,⟨Z3100,(R Z6720 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z778,Z4244,(R Z7648 u98 98),Z778⟩,⟨(R u27 Z1570 27),Z5081,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2547,(R Z5771 u36 36),Z2547,Z2547⟩,⟨Z3268,Z6854,Z3268,Z3268⟩⟩,⟨⟨Z989,Z4504,Z7782,Z989⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5245,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2697,Z6067,Z2697,Z2697⟩,⟨Z3437,(R Z6992 u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R Z7015 u104 104),(R u65 Z19 65)⟩,⟨(R Z1038 u82 82),(R Z4584 u36 36),(R Z7813 u104 104),(R Z1038 u82 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5301,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6190 u10 10) u74 74) u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3763,(R (R (R Z7257 u10 10) u74 74) u104 104),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1242,(R (R Z4789 u8 8) u36 36),Z1242,Z1242⟩,⟨(R u44 Z2235 44),Z5432,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2938 121),(R Z6536 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z673,(R (R Z4035 u8 8) u56 56),Z7431,Z673⟩,⟨(R u91 Z1427 91),Z4960,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,Z5641,Z2429,Z2429⟩,⟨Z3161,(R (R Z6761 u10 10) u74 74),Z3161,Z3161⟩⟩,⟨⟨Z813,Z4307,(R (R Z7691 u94 94) u98 98),Z813⟩,⟨Z1622,Z5124,Z1622,Z1622⟩,⟨Z2604,Z5844,Z2604,Z2604⟩,⟨Z3298,Z6883,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R Z7173 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R u18 Z1107 18),Z4648,Z7846,(R u18 Z1107 18)⟩,⟨(R u101 Z1995 101),Z5340,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2804,(R (R Z6221 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z424 1),Z3818,(R (R Z7282 u10 10) u74 74),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4827 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),(R Z5467 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R Z6572 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,(R Z4108 u56 56),Z7458,Z706⟩,⟨Z1503,Z5000,Z1503,Z1503⟩,⟨Z2445,(R Z5694 u56 56),Z2445,Z2445⟩,⟨Z3198,Z6788,Z3198,Z3198⟩⟩,⟨⟨Z830,Z4368,(R Z7739 u98 98),Z830⟩,⟨(R Z1654 u94 94),Z5178,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2647,Z5970,Z2647,Z2647⟩,⟨Z3314,(R Z6922 u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7197 u10 10) u74 74),Z141⟩,⟨(R u7 Z1156 7),Z4708,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u121 Z2106 121),Z5366,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2842,(R Z6310 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z554 91),Z3864,(R Z7335 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z4870 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,(R Z5505 u56 56),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6670,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z747,Z4180,Z7482,Z747⟩,⟨Z1519,Z5048,Z1519,Z1519⟩,⟨(R (R Z2483 u104 104) u108 108),Z5741,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3246,(R Z6837 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z936,Z4448,(R Z7762 u98 98),Z936⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨Z2684,(R (R Z6034 u10 10) u74 74),Z2684,Z2684⟩,⟨Z3375,(R Z6974 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z191,Z3689,(R (R (R Z7239 u10 10) u74 74) u94 94),Z191⟩,⟨Z1212,(R (R Z4758 u8 8) u36 36),Z1212,Z1212⟩,⟨(R u44 Z2175 44),Z5390,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2900,Z6486,Z2900,Z2900⟩⟩,⟨⟨Z621,(R Z3976 u8 8),(R Z7362 u104 104),Z621⟩,⟨(R u27 Z1395 27),Z4916,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z5587,Z2388,Z2388⟩,⟨Z3105,Z6725,Z3105,Z3105⟩⟩,⟨⟨Z789,Z4260,Z7654,Z789⟩,⟨(R u91 Z1584 91),Z5085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u18 Z2554 18),(R Z5776 u36 36),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3276,(R Z6859 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u18 Z1001 18),Z4520,Z7787,(R u18 Z1001 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5255,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 Z2703 37),Z6082,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3452,(R Z6997 u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7025,(R u65 Z25 65)⟩,⟨(R u85 Z1069 85),Z4600,(R Z7817 u104 104),(R u85 Z1069 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5309 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6197 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3786,(R (R Z7263 u10 10) u74 74),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1246,(R Z4797 u8 8),Z1246,Z1246⟩,⟨Z2276,Z5441,Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R (R Z6540 u98 98) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,(R Z4048 u8 8),(R Z7438 u94 94),Z680⟩,⟨Z1446,Z4979,Z1446,Z1446⟩,⟨Z2433,Z5656,Z2433,Z2433⟩,⟨Z3174,(R Z6768 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z817,Z4324,(R (R Z7695 u94 94) u98 98),Z817⟩,⟨Z1627,(R Z5134 u56 56),Z1627,Z1627⟩,⟨Z2621,Z5850,Z2621,Z2621⟩,⟨Z3302,(R (R (R Z6906 u10 10) u74 74) u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R (R Z7180 u10 10) u74 74) u104 104),Z88⟩,⟨Z1111,(R Z4660 u56 56),Z7850,Z1111⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5347,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2819,(R (R Z6226 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨(R Z455 u74 74),Z3825,(R (R Z7286 u10 10) u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4839 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,Z5478,Z2339,Z2339⟩,⟨(R u121 Z2975 121),Z6586,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4124,(R Z7463 u104 104),(R Z721 u94 94)⟩,⟨Z1507,(R (R Z5017 u36 36) u56 56),Z1507,Z1507⟩,⟨Z2449,(R Z5703 u56 56),Z2449,Z2449⟩,⟨(R Z3207 u94 94),Z6792,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u18 Z888 18),Z4396,(R (R Z7744 u98 98) u104 104),(R u18 Z888 18)⟩,⟨(R Z1658 u94 94),Z5184,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2662,(R Z5990 u98 98),Z2662,Z2662⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z175,Z3641,(R (R Z7201 u10 10) u74 74),Z175⟩,⟨(R Z1170 u21 21),Z4724,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2119 44),(R Z5373 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2855,Z6342,Z2855,Z2855⟩⟩,⟨⟨Z565,Z3874,(R (R Z7343 u94 94) u98 98),Z565⟩,⟨(R u91 Z1382 91),(R Z4888 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,Z5516,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6694,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z757,Z4212,Z7487,Z757⟩,⟨Z1526,Z5066,Z1526,Z1526⟩,⟨Z2488,(R Z5755 u36 36),Z2488,Z2488⟩,⟨Z3258,(R Z6843 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z964 91),Z4464,(R Z7766 u98 98),(R u91 Z964 91)⟩,⟨Z1791,(R Z5231 u56 56),Z1791,Z1791⟩,⟨Z2688,Z6042,Z2688,Z2688⟩,⟨Z3382,Z6979,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3694,(R (R (R Z7244 u10 10) u74 74) u94 94),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1229,(R Z4771 u8 8),Z1229,Z1229⟩,⟨Z2214,Z5400,Z2214,Z2214⟩,⟨(R Z2909 u104 104),(R Z6497 u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z642 u5 5),(R Z3991 u8 8),(R Z7371 u104 104),(R Z642 u5 5)⟩,⟨(R u27 Z1399 27),Z4924,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,(R Z5594 u56 56),Z2398,Z2398⟩,⟨(R u57 Z3118 57),Z6729,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4271,(R Z7663 u104 104),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),Z5091,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z5793,Z2562,Z2562⟩,⟨(R Z3285 u56 56),Z6870,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u18 Z1005 18),Z4536,Z7791,(R u18 Z1005 18)⟩,⟨(R u37 Z1885 37),(R Z5270 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z6088,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3469,(R Z7001 u104 104),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7007,(R u1 Z5 1)⟩,⟨Z1025,(R Z4556 u36 36),(R Z7805 u104 104),Z1025⟩,⟨(R u101 Z1892 101),Z5293,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),Z6100,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z287,Z3745,(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),Z287⟩,⟨Z1235,(R (R Z4780 u8 8) u56 56),Z1235,Z1235⟩,⟨Z2222,Z5409,Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R Z6514 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,(R Z4008 u8 8),Z7388,Z660⟩,⟨Z1420,Z4935,Z1420,Z1420⟩,⟨Z2414,(R Z5608 u36 36),Z2414,Z2414⟩,⟨(R u121 Z3142 121),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,Z4288,Z7676,Z806⟩,⟨Z1606,Z5115,Z1606,Z1606⟩,⟨(R (R Z2590 u82 82) u98 98),Z5805,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3291,Z6875,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,Z7030,(R u65 Z33 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4620,Z7837,(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5316,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2795,(R (R Z6209 u10 10) u74 74),Z2795,Z2795⟩⟩,⟨⟨(R Z400 u71 71),Z3799,(R (R (R Z7269 u10 10) u74 74) u104 104),(R Z400 u71 71)⟩,⟨Z1251,(R Z4806 u8 8),Z1251,Z1251⟩,⟨(R u101 Z2307 101),Z5457,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),(R Z6556 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z691,Z4080,(R Z7448 u98 98),Z691⟩,⟨Z1470,Z4988,Z1470,Z1470⟩,⟨Z2438,(R (R Z5668 u36 36) u56 56),Z2438,Z2438⟩,⟨Z3181,Z6774,Z3181,Z3181⟩⟩,⟨⟨Z822,Z4344,(R Z7719 u94 94),Z822⟩,⟨Z1641,(R (R Z5153 u36 36) u56 56),Z1641,Z1641⟩,⟨Z2632,(R Z5857 u56 56),Z2632,Z2632⟩,⟨Z3307,(R (R Z6912 u10 10) u74 74),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R (R Z7186 u10 10) u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1124 85),(R Z4680 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5352,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R Z6254 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z529 27),Z3840,(R Z7296 u94 94),(R u27 Z529 27)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R Z4857 u8 8),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R Z2350 u38 38),Z5494,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R Z6614 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,(R Z4152 u36 36),Z7475,Z728⟩,⟨Z1512,Z5029,Z1512,Z1512⟩,⟨(R u44 Z2454 44),Z5718,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,Z6824,Z3219,Z3219⟩⟩,⟨⟨(R u18 Z898 18),Z4416,(R Z7755 u98 98),(R u18 Z898 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5193,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2677,Z6008,Z2677,Z2677⟩,⟨Z3341,Z6941,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z184,Z3649,(R (R Z7232 u10 10) u74 74),Z184⟩,⟨Z1183,(R Z4740 u8 8),Z1183,Z1183⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z5378 u36 36) u56 56),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2887,Z6458,Z2887,Z2887⟩⟩,⟨⟨Z608,Z3881,(R Z7353 u98 98),Z608⟩,⟨(R u91 Z1388 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,(R (R Z5547 u36 36) u56 56),Z2378,Z2378⟩,⟨Z3089,Z6715,Z3089,Z3089⟩⟩,⟨⟨(R Z775 u71 71),Z4236,(R (R Z7644 u98 98) u104 104),(R Z775 u71 71)⟩,⟨(R u27 Z1564 27),Z5075,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),(R Z5762 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,Z6850,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z979 91),Z4488,(R Z7773 u104 104),(R u91 Z979 91)⟩,⟨Z1815,Z5242,Z1815,Z1815⟩,⟨Z2693,(R Z6063 u98 98),Z2693,Z2693⟩,⟨Z3390,(R Z6988 u94 94),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R Z7012 u104 104),(R u1 Z11 1)⟩,⟨Z1035,(R Z4572 u36 36),(R Z7810 u104 104),Z1035⟩,⟨(R u101 Z1898 101),Z5297,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,(R (R Z6185 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R Z296 u69 69),Z3754,(R (R (R Z7254 u10 10) u74 74) u98 98),(R Z296 u69 69)⟩,⟨Z1239,(R Z4786 u8 8),Z1239,Z1239⟩,⟨(R u44 Z2229 44),Z5416,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2934 121),(R Z6533 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4024 u8 8),Z7428,(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),Z4947,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2421,(R Z5634 u56 56),Z2421,Z2421⟩,⟨Z3155,(R (R Z6758 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z810,(R Z4300 u56 56),Z7682,Z810⟩,⟨Z1618,Z5121,Z1618,Z1618⟩,⟨Z2594,Z5820,Z2594,Z2594⟩,⟨Z3295,Z6880,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3575,Z7034,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4636 u56 56),Z7843,(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z5327,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2801,(R (R Z6217 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3814,(R (R Z7279 u10 10) u74 74),(R (R Z404 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4811 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z5462,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R Z6565 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4096,(R Z7452 u98 98),(R Z697 u10 10)⟩,⟨(R Z1496 u94 94),Z4996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2442 44),(R Z5689 u56 56),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3192,(R Z6782 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z827,(R Z4356 u56 56),(R Z7736 u98 98),Z827⟩,⟨Z1651,Z5173,Z1651,Z1651⟩,⟨Z2642,Z5954,Z2642,Z2642⟩,⟨Z3311,(R (R Z6916 u10 10) u74 74),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R Z7193 u10 10) u74 74),(R u65 Z118 65)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4696 u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2086,Z5361,Z2086,Z2086⟩,⟨Z2839,Z6282,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),Z3860,Z7303,(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2355 u38 38),(R Z5499 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6662,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u7 Z739 7),Z4168,Z7479,(R u7 Z739 7)⟩,⟨Z1516,Z5039,Z1516,Z1516⟩,⟨Z2471,Z5736,Z2471,Z2471⟩,⟨Z3239,(R Z6830 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u18 Z906 18),Z4436,(R Z7759 u98 98),(R u18 Z906 18)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5206,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2681,Z6022,Z2681,Z2681⟩,⟨Z3359,Z6945,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z188,Z3665,(R (R Z7236 u10 10) u74 74),Z188⟩,⟨Z1201,(R Z4755 u8 8),Z1201,Z1201⟩,⟨Z2170,Z5383,Z2170,Z2170⟩,⟨Z2894,Z6477,Z2894,Z2894⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3886,(R Z7358 u98 98),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),Z4909,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z5578,Z2382,Z2382⟩,⟨(R Z3101 u108 108),(R Z6721 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z780,Z4248,(R Z7649 u98 98),Z780⟩,⟨(R u27 Z1571 27),Z5082,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u18 Z2548 18),(R Z5773 u36 36),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3270,Z6855,Z3270,Z3270⟩⟩,⟨⟨(R u18 Z990 18),Z4508,Z7783,(R u18 Z990 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5251,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2698,(R Z6070 u104 104),Z2698,Z2698⟩,⟨Z3441,(R (R Z6993 u98 98) u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7022,(R u65 Z21 65)⟩,⟨(R Z1039 u82 82),(R Z4588 u36 36),(R Z7814 u104 104),(R Z1039 u82 82)⟩,⟨(R u101 Z1939 101),Z5304,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6193 u10 10) u74 74) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3780,(R (R Z7259 u10 10) u74 74),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1243,(R Z4792 u8 8),Z1243,Z1243⟩,⟨(R u44 Z2236 44),(R Z5433 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2939 121),(R (R Z6537 u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z674,(R (R Z4036 u8 8) u56 56),Z7432,Z674⟩,⟨(R u91 Z1428 91),(R Z4962 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,Z5644,Z2430,Z2430⟩,⟨Z3166,(R (R Z6762 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z814,Z4308,(R (R Z7692 u94 94) u98 98),Z814⟩,⟨Z1623,Z5127,Z1623,Z1623⟩,⟨Z2616,(R Z5847 u56 56),Z2616,Z2616⟩,⟨Z3299,(R (R Z6901 u10 10) u74 74),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3586,(R (R Z7176 u10 10) u74 74),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1108 18),Z4652,Z7847,(R u18 Z1108 18)⟩,⟨(R u101 Z1996 101),Z5341,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2805,(R (R Z6222 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨(R Z429 u10 10),Z3820,(R (R Z7283 u10 10) u74 74),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4828 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,(R (R Z5469 u36 36) u56 56),Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z6578,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z712,Z4112,Z7459,Z712⟩,⟨Z1504,(R Z5012 u36 36),Z1504,Z1504⟩,⟨(R u44 Z2446 44),Z5695,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3201,Z6789,Z3201,Z3201⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4372,(R Z7740 u98 98),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1655 u94 94),(R Z5179 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2649,Z5982,Z2649,Z2649⟩,⟨Z3315,(R Z6924 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z155,Z3635,(R (R Z7198 u10 10) u74 74),Z155⟩,⟨(R u7 Z1158 7),(R Z4712 u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z2112,Z5370,Z2112,Z2112⟩,⟨Z2850,Z6313,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),Z3866,Z7337,(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z5506,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6671,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z751,Z4183,Z7483,Z751⟩,⟨Z1520,Z5049,Z1520,Z1520⟩,⟨(R Z2485 u104 104),(R Z5748 u56 56),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3247,(R Z6839 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z941 27),Z4452,(R Z7763 u98 98),(R u27 Z941 27)⟩,⟨(R Z1786 u36 36),(R Z5218 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2685,(R (R Z6035 u10 10) u74 74),Z2685,Z2685⟩,⟨Z3376,Z6976,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z192,Z3690,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z192⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4759 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2179 44),Z5394,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2903,(R (R Z6493 u94 94) u98 98),Z2903,Z2903⟩⟩,⟨⟨Z628,(R Z3980 u8 8),Z7365,Z628⟩,⟨(R u27 Z1396 27),Z4919,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R Z5588 u36 36),Z2389,Z2389⟩,⟨(R u57 Z3106 57),Z6726,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z793,Z4264,Z7655,Z793⟩,⟨(R u91 Z1585 91),Z5086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u18 Z2557 18),(R Z5780 u36 36),(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3277,(R Z6861 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u18 Z1002 18),Z4524,Z7788,(R u18 Z1002 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5261,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2706 37),Z6085,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3456,(R Z6998 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,Z7026,(R u65 Z26 65)⟩,⟨(R u85 Z1070 85),Z4604,Z7833,(R u85 Z1070 85)⟩,⟨Z1958,Z5310,Z1958,Z1958⟩,⟨Z2781,(R (R Z6198 u10 10) u74 74),Z2781,Z2781⟩⟩,⟨⟨Z390,Z3787,(R (R Z7264 u10 10) u74 74),Z390⟩,⟨Z1247,(R Z4800 u8 8),Z1247,Z1247⟩,⟨(R u37 Z2278 37),Z5442,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),(R Z6549 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z681,Z4052,(R Z7440 u94 94),Z681⟩,⟨Z1447,Z4983,Z1447,Z1447⟩,⟨Z2434,Z5657,Z2434,Z2434⟩,⟨Z3175,(R Z6769 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z818,Z4328,(R (R Z7696 u94 94) u98 98),Z818⟩,⟨Z1628,Z5135,Z1628,Z1628⟩,⟨Z2623,Z5851,Z2623,Z2623⟩,⟨Z3303,(R (R (R Z6907 u10 10) u74 74) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R (R Z7182 u10 10) u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z1112 18),Z4664,Z7852,(R u18 Z1112 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5348 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2821,(R (R Z6229 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨Z512,Z3830,(R (R Z7287 u10 10) u74 74),Z512⟩,⟨(R u18 Z1318 18),(R Z4847 u8 8),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2341,(R Z5484 u56 56),Z2341,Z2341⟩,⟨(R u121 Z2976 121),Z6590,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4128,(R Z7464 u104 104),(R (R Z722 u74 74) u94 94)⟩,⟨Z1508,(R Z5018 u36 36),Z1508,Z1508⟩,⟨Z2450,Z5705,Z2450,Z2450⟩,⟨(R Z3208 u94 94),(R Z6819 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u18 Z890 18),Z4400,(R (R Z7745 u98 98) u104 104),(R u18 Z890 18)⟩,⟨Z1659,Z5185,Z1659,Z1659⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z5997 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3322,(R Z6935 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3642,(R (R (R Z7227 u10 10) u74 74) u94 94),Z176⟩,⟨(R u85 Z1175 85),Z4728,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2122,(R Z5374 u36 36),Z2122,Z2122⟩,⟨Z2856,Z6343,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),Z3875,(R Z7344 u94 94),(R u44 Z574 44)⟩,⟨(R u91 Z1383 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2373,Z5525,Z2373,Z2373⟩,⟨Z3052,Z6702,Z3052,Z3052⟩⟩,⟨⟨Z760,(R Z4216 u36 36),Z7488,Z760⟩,⟨(R u27 Z1554 27),Z5067,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R (R Z5757 u36 36) u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R Z6844 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z967 91),Z4468,(R Z7768 u98 98),(R u91 Z967 91)⟩,⟨Z1799,Z5232,Z1799,Z1799⟩,⟨Z2689,Z6054,Z2689,Z2689⟩,⟨Z3384,Z6980,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3696,(R (R (R Z7245 u10 10) u74 74) u94 94),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1230,(R Z4772 u8 8),Z1230,Z1230⟩,⟨(R Z2217 u108 108),Z5401,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2910 u104 104),(R Z6498 u94 94),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z644 u5 5),(R Z3992 u8 8),(R Z7372 u104 104),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),Z4925,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z5595,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z6730,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4272,(R Z7664 u104 104),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),Z5095,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2568,Z5796,Z2568,Z2568⟩,⟨(R Z3286 u56 56),Z6871,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z1008,(R Z4540 u56 56),Z7794,Z1008⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5273 u36 36) u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6090,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7008,(R u1 Z6 1)⟩,⟨Z1032,(R Z4560 u36 36),(R Z7806 u104 104),Z1032⟩,⟨(R u101 Z1894 101),(R Z5294 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6170 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z289,Z3746,(R (R (R Z7251 u10 10) u74 74) u98 98),Z289⟩,⟨Z1236,(R Z4782 u8 8),Z1236,Z1236⟩,⟨(R u44 Z2224 44),(R Z5412 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),(R Z6522 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4012 u8 8) u36 36),(R Z7424 u98 98),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z4939,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R Z5609 u36 36),Z2415,Z2415⟩,⟨(R u121 Z3143 121),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,Z4292,Z7678,Z807⟩,⟨Z1608,Z5116,Z1608,Z1608⟩,⟨(R (R Z2591 u82 82) u98 98),Z5809,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3292,Z6876,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,Z7031,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4624,Z7839,(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R Z5317 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2797,(R (R Z6210 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3810,(R (R (R Z7270 u10 10) u74 74) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1252,(R Z4807 u8 8),Z1252,Z1252⟩,⟨(R u101 Z2310 101),Z5458,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),(R Z6558 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4084 u36 36),(R Z7449 u98 98),(R Z692 u10 10)⟩,⟨(R Z1472 u21 21),Z4989,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2439,(R Z5669 u36 36),Z2439,Z2439⟩,⟨Z3183,Z6776,Z3183,Z3183⟩⟩,⟨⟨Z823,Z4348,(R Z7721 u94 94),Z823⟩,⟨Z1642,(R Z5161 u56 56),Z1642,Z1642⟩,⟨Z2636,(R Z5858 u56 56),Z2636,Z2636⟩,⟨Z3308,(R (R Z6913 u10 10) u74 74),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R Z7190 u10 10) u74 74),(R u1 Z103 1)⟩,⟨(R u85 Z1125 85),Z4684,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2067 57),Z5356,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2831 u56 56),Z6260,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3854,(R Z7297 u98 98),(R u27 Z531 27)⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R Z4859 u8 8) u36 36),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R Z2351 u38 38),(R Z5495 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R Z6622 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u7 Z729 7),Z4156,Z7476,(R u7 Z729 7)⟩,⟨Z1513,Z5030,Z1513,Z1513⟩,⟨Z2455,Z5719,Z2455,Z2455⟩,⟨Z3233,Z6825,Z3233,Z3233⟩⟩,⟨⟨(R u18 Z899 18),Z4424,(R Z7756 u98 98),(R u18 Z899 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5201,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2678,Z6014,Z2678,Z2678⟩,⟨Z3351,Z6942,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z185,Z3651,(R (R Z7233 u10 10) u74 74),Z185⟩,⟨(R u85 Z1187 85),(R Z4742 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5379 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2889,Z6459,Z2889,Z2889⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3882,(R (R Z7354 u98 98) u104 104),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R Z4902 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z5567,Z2379,Z2379⟩,⟨Z3096,Z6716,Z3096,Z3096⟩⟩,⟨⟨(R Z776 u71 71),(R Z4239 u56 56),(R Z7646 u98 98),(R Z776 u71 71)⟩,⟨(R u27 Z1565 27),Z5076,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R Z5765 u36 36),Z2537,Z2537⟩,⟨Z3265,Z6851,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z980 91),Z4496,(R Z7774 u104 104),(R u91 Z980 91)⟩,⟨Z1817,(R Z5243 u56 56),Z1817,Z1817⟩,⟨Z2695,(R Z6064 u98 98),Z2695,Z2695⟩,⟨Z3403,(R Z6989 u94 94),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,(R Z7013 u104 104),(R u1 Z15 1)⟩,⟨(R Z1036 u82 82),(R (R Z4576 u36 36) u56 56),(R Z7811 u104 104),(R Z1036 u82 82)⟩,⟨(R u101 Z1899 101),(R Z5299 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,(R (R Z6186 u10 10) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R Z297 u69 69),Z3756,(R (R (R Z7255 u10 10) u74 74) u98 98),(R Z297 u69 69)⟩,⟨Z1240,(R Z4787 u8 8),Z1240,Z1240⟩,⟨(R u44 Z2230 44),Z5417,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2935 121),(R Z6534 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4028 u8 8),Z7429,(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),Z4949,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2425,Z5636,Z2425,Z2425⟩,⟨Z3158,(R (R Z6759 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z811,Z4303,Z7685,Z811⟩,⟨Z1620,Z5122,Z1620,Z1620⟩,⟨Z2597,Z5829,Z2597,Z2597⟩,⟨Z3296,Z6881,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,Z7035,(R u1 Z39 1)⟩,⟨Z1095,Z4640,Z7844,Z1095⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5333,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2802,(R (R Z6218 u10 10) u74 74),Z2802,Z2802⟩⟩,⟨⟨(R Z405 u104 104),Z3816,(R (R Z7280 u10 10) u74 74),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4822 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z5463,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z6566 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z699,Z4100,(R Z7453 u104 104),Z699⟩,⟨Z1501,Z4997,Z1501,Z1501⟩,⟨Z2443,Z5690,Z2443,Z2443⟩,⟨Z3195,(R Z6785 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z828,Z4360,(R Z7737 u98 98),Z828⟩,⟨Z1652,(R Z5174 u56 56),Z1652,Z1652⟩,⟨Z2644,(R (R Z5961 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3312,Z6917,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R (R Z7194 u10 10) u74 74) u104 104),(R u65 Z129 65)⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z5362,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2840,Z6286,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),Z3861,(R Z7333 u98 98),(R u91 Z548 91)⟩,⟨(R u27 Z1368 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2361,(R Z5503 u56 56),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6663,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u7 Z742 7),Z4172,Z7480,(R u7 Z742 7)⟩,⟨Z1517,Z5042,Z1517,Z1517⟩,⟨Z2477,Z5737,Z2477,Z2477⟩,⟨Z3240,(R Z6833 u94 94),Z3240,Z3240⟩⟩,⟨⟨(R u18 Z908 18),Z4440,(R Z7760 u98 98),(R u18 Z908 18)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5211,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2682,Z6026,Z2682,Z2682⟩,⟨Z3372,(R Z6972 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z189,Z3668,(R (R Z7237 u10 10) u74 74),Z189⟩,⟨Z1203,(R Z4756 u8 8),Z1203,Z1203⟩,⟨(R u44 Z2171 44),Z5387,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2896,Z6478,Z2896,Z2896⟩⟩,⟨⟨Z618,Z3890,(R Z7359 u98 98),Z618⟩,⟨(R u91 Z1393 91),Z4913,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2385,Z5579,Z2385,Z2385⟩,⟨(R Z3102 u108 108),Z6722,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z783,Z4252,(R Z7650 u98 98),Z783⟩,⟨(R u27 Z1572 27),Z5083,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u18 Z2551 18),(R Z5774 u36 36),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3271,(R Z6857 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u18 Z992 18),Z4512,Z7784,(R u18 Z992 18)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5252,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2699,(R Z6072 u104 104),Z2699,Z2699⟩,⟨Z3443,(R Z6995 u98 98),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7023,(R u65 Z22 65)⟩,⟨Z1040,Z4592,(R Z7815 u104 104),Z1040⟩,⟨(R u101 Z1940 101),Z5305,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z6194 u10 10) u74 74) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3783,(R (R Z7260 u10 10) u74 74),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1244,(R Z4793 u8 8),Z1244,Z1244⟩,⟨(R u44 Z2239 44),Z5437,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2940 121),(R (R Z6538 u98 98) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,(R Z4040 u8 8),(R (R Z7434 u94 94) u98 98),Z675⟩,⟨(R u91 Z1429 91),Z4963,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,(R Z5648 u56 56),Z2431,Z2431⟩,⟨Z3172,(R (R Z6763 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z815,Z4312,(R (R Z7693 u94 94) u98 98),Z815⟩,⟨Z1624,Z5131,Z1624,Z1624⟩,⟨Z2618,(R Z5848 u56 56),Z2618,Z2618⟩,⟨Z3300,(R (R Z6902 u10 10) u74 74),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,(R (R (R Z7177 u10 10) u74 74) u94 94),(R u65 Z62 65)⟩,⟨Z1109,Z4656,Z7848,Z1109⟩,⟨(R u101 Z1998 101),(R Z5342 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,(R (R Z6224 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3823,(R (R Z7284 u10 10) u74 74),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4836 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,Z5475,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z6580,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4116,Z7460,(R (R Z718 u74 74) u94 94)⟩,⟨Z1505,(R Z5013 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2447 44),Z5696,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3205,Z6790,Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4380,(R (R Z7742 u98 98) u104 104),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1656 u94 94),Z5180,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2651,(R Z5986 u94 94),Z2651,Z2651⟩,⟨Z3316,Z6926,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3637,(R (R Z7199 u10 10) u74 74),(R (R Z163 u8 8) u36 36)⟩,⟨(R u7 Z1167 7),(R Z4716 u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z2117,Z5371,Z2117,Z2117⟩,⟨Z2853,(R Z6318 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z557 91),Z3868,Z7339,(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z4874 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z5507,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6673,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z753,Z4184,Z7484,Z753⟩,⟨Z1522,Z5060,Z1522,Z1522⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5749 u56 56),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3251,(R (R Z6840 u98 98) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z945 27),(R Z4456 u56 56),(R Z7764 u98 98),(R u27 Z945 27)⟩,⟨(R Z1787 u36 36),Z5219,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R (R Z6036 u10 10) u74 74),Z2686,Z2686⟩,⟨Z3378,Z6977,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z193,Z3691,(R (R (R Z7242 u10 10) u74 74) u94 94),Z193⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4768 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2181,Z5398,Z2181,Z2181⟩,⟨(R Z2906 u104 104),(R (R Z6494 u94 94) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z631,(R Z3984 u8 8),Z7366,Z631⟩,⟨(R u27 Z1397 27),Z4921,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z5591,Z2392,Z2392⟩,⟨(R u57 Z3112 57),Z6727,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z796,Z4267,Z7656,Z796⟩,⟨(R u91 Z1586 91),Z5089,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u18 Z2559 18),(R (R Z5783 u36 36) u56 56),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3280,(R Z6862 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u18 Z1003 18),Z4528,Z7789,(R u18 Z1003 18)⟩,⟨(R u37 Z1879 37),(R Z5264 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z6086,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3463,(R Z6999 u98 98),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,Z7027,(R u65 Z27 65)⟩,⟨(R u85 Z1073 85),(R Z4608 u56 56),Z7834,(R u85 Z1073 85)⟩,⟨(R u37 Z1959 37),Z5313,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z391,Z3789,(R (R (R Z7266 u10 10) u74 74) u104 104),Z391⟩,⟨Z1248,(R Z4802 u8 8),Z1248,Z1248⟩,⟨(R u37 Z2285 37),Z5443,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),(R Z6550 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,Z4060,(R Z7444 u98 98),Z685⟩,⟨Z1450,Z4984,Z1450,Z1450⟩,⟨Z2435,(R Z5659 u56 56),Z2435,Z2435⟩,⟨Z3178,Z6770,Z3178,Z3178⟩⟩,⟨⟨Z819,(R Z4332 u36 36),(R Z7699 u94 94),Z819⟩,⟨Z1629,Z5142,Z1629,Z1629⟩,⟨Z2626,Z5852,Z2626,Z2626⟩,⟨Z3304,(R (R Z6908 u10 10) u74 74),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7183 u10 10) u74 74),(R u1 Z92 1)⟩,⟨(R u18 Z1113 18),Z4668,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5349,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2824,(R (R Z6230 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z515 27),Z3833,(R (R Z7290 u10 10) u74 74),(R u27 Z515 27)⟩,⟨(R u18 Z1322 18),(R Z4852 u8 8),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2342,Z5488,Z2342,Z2342⟩,⟨(R u121 Z2977 121),Z6598,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4140,(R Z7466 u104 104),(R (R Z723 u74 74) u94 94)⟩,⟨Z1509,Z5021,Z1509,Z1509⟩,⟨Z2451,(R Z5708 u36 36),Z2451,Z2451⟩,⟨(R Z3209 u94 94),Z6820,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u18 Z892 18),Z4404,(R (R Z7746 u98 98) u104 104),(R u18 Z892 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5188 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z5998 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3326,(R Z6936 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z181,Z3644,(R (R (R Z7228 u10 10) u74 74) u98 98),Z181⟩,⟨(R u85 Z1176 85),Z4732,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2128 44),(R Z5375 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2857,Z6348,Z2857,Z2857⟩⟩,⟨⟨(R u44 Z583 44),Z3876,(R Z7347 u94 94),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),(R Z4892 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z5529,Z2374,Z2374⟩,⟨(R u44 Z3069 44),Z6704,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z771 u71 71),Z4224,(R (R Z7633 u94 94) u98 98),(R Z771 u71 71)⟩,⟨(R u27 Z1558 27),(R Z5069 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R Z5758 u36 36),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3260,(R Z6846 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z971 91),Z4472,(R Z7770 u104 104),(R u91 Z971 91)⟩,⟨Z1812,Z5235,Z1812,Z1812⟩,⟨Z2690,(R Z6058 u94 94),Z2690,Z2690⟩,⟨Z3385,(R (R Z6982 u94 94) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3699,(R (R (R Z7246 u10 10) u74 74) u94 94),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1232,(R Z4773 u8 8),Z1232,Z1232⟩,⟨(R Z2219 u108 108),(R Z5404 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u104 104),(R Z6499 u94 94),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z647,(R Z3996 u8 8),(R Z7373 u104 104),Z647⟩,⟨(R u27 Z1401 27),Z4930,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z5601,Z2403,Z2403⟩,⟨(R u121 Z3136 121),(R (R Z6748 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4276 u36 36),Z7673,(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z5096,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,(R Z5798 u56 56),Z2578,Z2578⟩,⟨(R Z3288 u56 56),Z6872,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1014,Z4544,Z7795,Z1014⟩,⟨(R u101 Z1889 101),(R Z5274 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6094,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3472,Z7004,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R Z7010 u104 104),(R u1 Z9 1)⟩,⟨Z1033,(R Z4564 u36 36),(R Z7807 u104 104),Z1033⟩,⟨(R u101 Z1895 101),Z5295,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6174 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3749,(R (R (R Z7252 u10 10) u74 74) u98 98),(R Z294 u69 69)⟩,⟨Z1237,(R Z4784 u8 8),Z1237,Z1237⟩,⟨(R u44 Z2226 44),(R Z5413 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2932 121),(R Z6526 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4016 u8 8),Z7425,(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z4940,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,Z5619,Z2418,Z2418⟩,⟨(R u121 Z3144 121),(R (R Z6755 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z808,Z4296,Z7679,Z808⟩,⟨Z1615,Z5119,Z1615,Z1615⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z5812 u56 56),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3293,Z6877,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7032,Z35⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4628,Z7840,(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z5321,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2799,(R (R Z6211 u10 10) u74 74),Z2799,Z2799⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3811,(R (R (R Z7271 u10 10) u74 74) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1253,(R (R Z4809 u8 8) u56 56),Z1253,Z1253⟩,⟨(R u101 Z2311 101),(R Z5460 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),(R Z6562 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4088,(R Z7450 u98 98),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),Z4994,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2440 44),Z5687,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3186,Z6777,Z3186,Z3186⟩⟩,⟨⟨Z825,Z4352,(R (R Z7733 u98 98) u104 104),Z825⟩,⟨Z1649,Z5165,Z1649,Z1649⟩,⟨Z2639,(R Z5863 u56 56),Z2639,Z2639⟩,⟨Z3309,(R (R Z6914 u10 10) u74 74),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R (R Z7191 u10 10) u74 74) u94 94),(R u65 Z116 65)⟩,⟨(R u85 Z1131 85),Z4688,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2074 57),(R Z5359 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2834,(R Z6262 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),Z3858,(R Z7299 u104 104),(R u91 Z541 91)⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z4861 u8 8) u36 36),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2353 u38 38),Z5496,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R Z6626 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u7 Z732 7),Z4160,Z7477,(R u7 Z732 7)⟩,⟨Z1514,Z5033,Z1514,Z1514⟩,⟨Z2464,(R Z5734 u56 56),Z2464,Z2464⟩,⟨Z3234,Z6827,Z3234,Z3234⟩⟩,⟨⟨(R u18 Z901 18),Z4428,(R Z7757 u98 98),(R u18 Z901 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5204 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2679,Z6016,Z2679,Z2679⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z186,Z3661,(R (R Z7234 u10 10) u74 74),Z186⟩,⟨(R u85 Z1189 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5381 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2890,(R Z6462 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3883,(R Z7356 u98 98),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),Z4904,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R Z5568 u56 56),Z2380,Z2380⟩,⟨(R Z3099 u108 108),Z6719,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z777,(R Z4240 u56 56),(R Z7647 u98 98),Z777⟩,⟨(R u27 Z1566 27),Z5077,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R (R Z5770 u36 36) u56 56),Z2541,Z2541⟩,⟨Z3267,Z6853,Z3267,Z3267⟩⟩,⟨⟨Z985,(R Z4500 u56 56),(R Z7775 u104 104),Z985⟩,⟨Z1854,Z5244,Z1854,Z1854⟩,⟨Z2696,Z6066,Z2696,Z2696⟩,⟨Z3405,(R Z6990 u94 94),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3542,(R Z7014 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1037 u82 82),(R Z4580 u36 36),(R Z7812 u104 104),(R Z1037 u82 82)⟩,⟨(R u101 Z1901 101),Z5300,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,(R (R (R Z6189 u10 10) u74 74) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z298 u69 69),Z3757,(R (R (R Z7256 u10 10) u74 74) u98 98),(R Z298 u69 69)⟩,⟨Z1241,(R Z4788 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2233 44),Z5431,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2937 121),(R Z6535 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R Z4032 u8 8),Z7430,Z671⟩,⟨(R u91 Z1426 91),Z4957,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,(R Z5639 u56 56),Z2427,Z2427⟩,⟨Z3160,(R (R Z6760 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z812,Z4304,(R (R Z7688 u94 94) u98 98),Z812⟩,⟨Z1621,(R Z5123 u56 56),Z1621,Z1621⟩,⟨Z2600,(R Z5839 u56 56),Z2600,Z2600⟩,⟨Z3297,Z6882,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3578,Z7036,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1106 18),Z4644,Z7845,(R u18 Z1106 18)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5337,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2803,(R (R Z6219 u10 10) u74 74),Z2803,Z2803⟩⟩,⟨⟨(R u1 Z417 1),Z3817,(R (R Z7281 u10 10) u74 74),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4826 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),(R Z5464 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),(R Z6570 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z701,Z4104,Z7455,Z701⟩,⟨Z1502,Z4999,Z1502,Z1502⟩,⟨Z2444,Z5691,Z2444,Z2444⟩,⟨Z3196,Z6787,Z3196,Z3196⟩⟩,⟨⟨Z829,Z4364,(R Z7738 u98 98),Z829⟩,⟨(R Z1653 u94 94),Z5176,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2646,(R (R Z5962 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3313,(R Z6921 u94 94),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R (R Z7196 u10 10) u74 74),(R u65 Z130 65)⟩,⟨(R u7 Z1154 7),Z4704,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u121 Z2102 121),(R Z5363 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,(R Z6309 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z3862,Z7334,(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R Z5504 u56 56),Z2362,Z2362⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6666,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4176 u56 56),Z7481,(R u7 Z744 7)⟩,⟨Z1518,(R Z5043 u56 56),Z1518,Z1518⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5739 u56 56),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3245,(R Z6835 u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u18 Z909 18),Z4444,(R Z7761 u98 98),(R u18 Z909 18)⟩,⟨(R Z1737 u38 38),Z5213,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2683,(R (R Z6033 u10 10) u74 74),Z2683,Z2683⟩,⟨Z3373,Z6973,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z190,Z3670,(R (R (R (R Z7238 u10 10) u74 74) u94 94) u98 98),Z190⟩,⟨Z1206,(R Z4757 u8 8),Z1206,Z1206⟩,⟨(R u44 Z2172 44),Z5388,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2898,Z6479,Z2898,Z2898⟩⟩,⟨⟨Z619,Z3891,(R Z7360 u98 98),Z619⟩,⟨Z1394,Z4914,Z1394,Z1394⟩,⟨Z2386,(R Z5583 u56 56),Z2386,Z2386⟩,⟨(R Z3103 u108 108),(R Z6723 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z787,Z4256,(R Z7652 u104 104),Z787⟩,⟨(R u91 Z1580 91),(R Z5084 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,(R (R Z5775 u36 36) u56 56),Z2553,Z2553⟩,⟨Z3274,(R Z6858 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u18 Z1000 18),(R Z4516 u36 36),Z7785,(R u18 Z1000 18)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5254 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2700,Z6081,Z2700,Z2700⟩,⟨Z3446,(R Z6996 u98 98),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,Z7024,(R u65 Z23 65)⟩,⟨(R Z1041 u82 82),Z4596,(R Z7816 u104 104),(R Z1041 u82 82)⟩,⟨(R u101 Z1941 101),(R Z5308 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z6196 u10 10) u74 74) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3784,(R (R Z7262 u10 10) u74 74),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1245,(R (R Z4795 u8 8) u56 56),Z1245,Z1245⟩,⟨(R u44 Z2242 44),(R Z5439 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2941 121),(R (R Z6539 u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,(R Z4044 u8 8),(R Z7435 u94 94),Z679⟩,⟨(R u91 Z1430 91),Z4967,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,Z5650,Z2432,Z2432⟩,⟨Z3173,Z6767,Z3173,Z3173⟩⟩,⟨⟨Z816,Z4320,(R (R Z7694 u94 94) u98 98),Z816⟩,⟨Z1626,Z5132,Z1626,Z1626⟩,⟨Z2620,(R Z5849 u56 56),Z2620,Z2620⟩,⟨Z3301,(R (R Z6905 u10 10) u74 74),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3589,(R (R (R Z7178 u10 10) u74 74) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1110,(R Z4659 u56 56),Z7849,Z1110⟩,⟨(R (R Z2009 u71 71) u104 104),Z5345,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2817,(R (R Z6225 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R (R Z7285 u10 10) u74 74),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4838 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2333,(R Z5477 u56 56),Z2333,Z2333⟩,⟨(R u121 Z2974 121),Z6582,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4120,(R Z7462 u104 104),(R (R Z720 u74 74) u94 94)⟩,⟨Z1506,(R Z5014 u36 36),Z1506,Z1506⟩,⟨(R u44 Z2448 44),Z5699,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3206 u94 94),Z6791,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u18 Z887 18),(R Z4384 u36 36),(R (R Z7743 u98 98) u104 104),(R u18 Z887 18)⟩,⟨Z1657,Z5181,Z1657,Z1657⟩,⟨Z2656,(R Z5989 u98 98),Z2656,Z2656⟩,⟨Z3317,Z6928,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3639,(R (R Z7200 u10 10) u74 74),(R (R Z164 u8 8) u36 36)⟩,⟨(R u7 Z1168 7),(R Z4720 u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u44 Z2118 44),Z5372,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2854,Z6338,Z2854,Z2854⟩⟩,⟨⟨Z560,Z3873,Z7340,Z560⟩,⟨(R u91 Z1381 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2370,Z5508,Z2370,Z2370⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6692,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z754,Z4188,Z7486,Z754⟩,⟨Z1524,Z5061,Z1524,Z1524⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5754 u36 36),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3257,(R Z6842 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z954 27),Z4460,(R Z7765 u98 98),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),Z5228,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,Z6038,Z2687,Z2687⟩,⟨Z3380,Z6978,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3692,(R (R (R Z7243 u10 10) u74 74) u94 94),Z247⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4769 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2207,(R Z5399 u56 56),Z2207,Z2207⟩,⟨(R Z2908 u104 104),(R (R Z6496 u94 94) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z640 u5 5),(R Z3988 u8 8),Z7367,(R Z640 u5 5)⟩,⟨(R u27 Z1398 27),Z4922,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,Z5592,Z2394,Z2394⟩,⟨(R u57 Z3117 57),Z6728,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4268,(R Z7661 u104 104),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z5090,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u18 Z2560 18),Z5789,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3283,Z6869,Z3283,Z3283⟩⟩,⟨⟨(R u18 Z1004 18),Z4532,Z7790,(R u18 Z1004 18)⟩,⟨(R u37 Z1880 37),(R Z5269 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2712 37),Z6087,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3465,(R Z7000 u98 98),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,Z7028,(R u65 Z31 65)⟩,⟨(R u85 Z1077 85),Z4612,Z7835,(R u85 Z1077 85)⟩,⟨(R u37 Z1960 37),Z5314,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2792,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2792,Z2792⟩⟩,⟨⟨Z393,Z3791,(R (R (R Z7267 u10 10) u74 74) u104 104),Z393⟩,⟨Z1249,(R (R Z4803 u8 8) u36 36),Z1249,Z1249⟩,⟨(R u37 Z2291 37),(R Z5450 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),(R Z6552 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z686,Z4064,(R (R Z7445 u98 98) u104 104),Z686⟩,⟨Z1457,Z4985,Z1457,Z1457⟩,⟨(R u44 Z2436 44),(R Z5664 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3179,(R Z6771 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z820,Z4336,(R Z7701 u94 94),Z820⟩,⟨Z1631,(R Z5144 u56 56),Z1631,Z1631⟩,⟨Z2627,(R Z5853 u56 56),Z2627,Z2627⟩,⟨Z3305,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R (R Z7184 u10 10) u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z1114 18),Z4672,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5350,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R Z6250 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R (R Z7291 u10 10) u74 74),(R u27 Z518 27)⟩,⟨(R u18 Z1325 18),(R Z4853 u8 8),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2345,(R Z5490 u56 56),Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R Z6606 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4144,(R Z7467 u104 104),Z724⟩,⟨Z1510,Z5022,Z1510,Z1510⟩,⟨(R u44 Z2452 44),(R Z5709 u36 36),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3210 u94 94),(R Z6821 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u18 Z894 18),(R Z4408 u56 56),(R (R Z7747 u98 98) u104 104),(R u18 Z894 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5190,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,(R Z5999 u104 104),Z2675,Z2675⟩,⟨Z3337,(R Z6938 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,Z3645,(R (R Z7229 u10 10) u74 74),Z182⟩,⟨(R u85 Z1178 85),(R Z4734 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2129 44),(R Z5376 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2858,(R Z6454 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z586 u10 10),Z3879,(R Z7349 u94 94),(R Z586 u10 10)⟩,⟨(R u91 Z1385 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R Z5538 u56 56),Z2376,Z2376⟩,⟨(R u44 Z3072 44),Z6710,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z772 u71 71),Z4228,(R Z7640 u94 94),(R Z772 u71 71)⟩,⟨(R u27 Z1559 27),Z5070,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R Z5759 u36 36),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,(R Z6847 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z973 91),(R Z4476 u36 36),(R Z7771 u104 104),(R u91 Z973 91)⟩,⟨Z1813,Z5240,Z1813,Z1813⟩,⟨Z2691,(R Z6061 u98 98),Z2691,Z2691⟩,⟨Z3386,(R Z6983 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3742,(R (R (R Z7247 u10 10) u74 74) u94 94),(R (R Z272 u5 5) u38 38)⟩,⟨Z1233,(R Z4777 u8 8),Z1233,Z1233⟩,⟨(R Z2220 u108 108),Z5406,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),(R Z6510 u94 94),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z648,(R Z4000 u8 8),(R Z7375 u104 104),Z648⟩,⟨(R u27 Z1403 27),Z4931,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z5602,Z2404,Z2404⟩,⟨(R u121 Z3137 121),(R (R Z6749 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,Z4280,Z7674,Z804⟩,⟨(R u91 Z1597 91),(R Z5098 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),Z5799,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3289 u56 56),Z6873,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1021,Z4548,(R Z7803 u104 104),Z1021⟩,⟨(R u101 Z1890 101),Z5285,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6095,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3475,Z7005,Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38973 ok38973)
