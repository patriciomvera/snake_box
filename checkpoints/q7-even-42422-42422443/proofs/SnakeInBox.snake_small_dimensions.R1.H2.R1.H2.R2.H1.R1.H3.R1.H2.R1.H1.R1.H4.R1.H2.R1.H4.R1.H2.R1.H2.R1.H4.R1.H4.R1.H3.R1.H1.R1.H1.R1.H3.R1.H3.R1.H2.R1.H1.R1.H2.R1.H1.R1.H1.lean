import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651400097918) (lf 57349) (lf 57349)) (lf 1369129474381430828) (lf 9224371956933029675162) (lf 140754603163838)) (node (node (lf 11745222791) (lf 8265105201110486532124) (lf 11745222791) (lf 11745222791)) (lf 12685107355) (lf 8634112179769926238370) (lf 3457325)) (node (node (lf 33537051025421) (lf 9372063005305799114848) (lf 33537051025421) (lf 33537051025421)) (lf 11806492703664571351088) (lf 2056427) (lf 3391869)) (node (node (lf 89464347826474012186542088) (lf 103365099356196) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1712209) (lf 16980549861) (lf 131954482937896))) (node (node (node (lf 73733) (lf 1035951072684589152) (lf 73733) (lf 73733)) (lf 16174686381) (lf 139103053717661) (lf 141304359002353)) (node (node (lf 114358739894408) (lf 8265105207707556298792) (lf 114358739894408) (lf 114358739894408)) (lf 68723839311925) (lf 1099008067021611234) (lf 3350935)) (node (node (lf 122606218076303) (lf 103363488743436) (lf 122606218076303) (lf 122606218076303)) (lf 127008023060679) (lf 139104127590605) (lf 878297595049787416)) (node (node (lf 15772016813) (lf 114361826410556) (lf 15772016813) (lf 15772016813)) (lf 14430150867) (lf 2056315) (lf 1144021519279570988))) (node (node (node (lf 4764917767) (lf 138554572824700) (lf 4764917767) (lf 4764917767)) (lf 516153) (lf 105785658228184424395685918) (lf 9482770506747171700960)) (node (node (lf 2080579607) (lf 1008916280579457088) (lf 2080579607) (lf 2080579607)) (lf 139101174472885) (lf 1908841) (lf 3227993)) (node (node (lf 55528894308389) (lf 96767358402586) (lf 55528894308389) (lf 55528894308389)) (lf 12175328519692063621130) (lf 141303419347153) (lf 878304192388087836)) (node (node (lf 59927477723149) (lf 140752387571806) (lf 59927477723149) (lf 59927477723149)) (lf 122609976533143) (lf 70926889361469) (lf 1035935128759353396))) (node (node (node (lf 110512261243017) (lf 7896161310237346398232) (lf 110512261243017) (lf 110512261243017)) (lf 8120639529) (lf 6510338129) (lf 3326221)) (node (node (lf 1269787) (lf 131956429357152) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 136904835899561) (lf 3211631)) (node (node (lf 8412526040113556504708) (lf 1622086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465223) (lf 1859795) (lf 963877533244899358)) (node (lf 130303739076749) (lf 1549304248956256280) (lf 141304224653501) (lf 963877535526600768)))) (node (node (node (node (lf 286727) (lf 1035944475614822484) (lf 286727) (lf 286727)) (lf 132503030849709) (lf 68725987057693) (lf 2105473)) (node (node (lf 927837191354310790) (lf 8264916051025648255006) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845856923) (lf 64328745918501) (lf 3309873)) (node (node (lf 6241361933) (lf 76974940848136) (lf 6241361933) (lf 6241361933)) (lf 9445602264933595545776) (lf 1639378441399517284) (lf 3359103)) (node (node (lf 128104984289445) (lf 122056797306916) (lf 128104984289445) (lf 128104984289445)) (lf 184724396580942) (lf 16443547829) (lf 878297596391964716))) (node (node (node (lf 303109) (lf 1144037459110920259) (lf 303109) (lf 303109)) (lf 16174817457) (lf 9298154428528259072156) (lf 141304358969569)) (node (node (lf 1204243) (lf 1144024268058640428) (lf 1204243) (lf 1204243)) (lf 68723570810925) (lf 1099008067021611172) (lf 3522881)) (node (node (lf 999886538786652302) (lf 127552744914956) (lf 999886538786652302) (lf 999886538786652302)) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 109964250251288)) (node (node (lf 128655344107682) (lf 129754989428796) (lf 128655344107682) (lf 128655344107682)) (lf 1744981) (lf 17114833147) (lf 1008913530592428078))) (node (node (node (lf 13355786375) (lf 1144050657881211000) (lf 13355786375) (lf 13355786375)) (lf 1515671) (lf 140202699612375) (lf 9482761497348356702400)) (node (node (lf 10268893319) (lf 9150593972437638709312) (lf 10268893319) (lf 10268893319)) (lf 103915996946589) (lf 66527500738601) (lf 3162463)) (node (node (lf 95119098552483) (lf 122056126218266) (lf 95119098552483) (lf 95119098552483)) (lf 1695939) (lf 141303419314353) (lf 963877533110681628)) (node (lf 15906250925) (lf 122060220711062) (lf 114852675792889672658288700) (lf 1144021519816441908))) (node (node (node (lf 221195) (lf 9150548914451132366872) (lf 221195) (lf 221195)) (lf 12416622745) (lf 8657838173) (lf 3293455)) (node (node (lf 85232590957988797898440714) (lf 1144040762612105318) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12819325103) (lf 132506789159081) (lf 3359091)) (node (node (lf 6912598055) (lf 1900648) (lf 6912598055) (lf 6912598055)) (lf 6375989319) (lf 8121131109) (lf 1135014319085289502)) (node (lf 3288719399) (lf 6376087635) (lf 139104127525053) (lf 131954483134528)))) (node (node (node (node (lf 1597573) (lf 1144030866671910996) (lf 1597573) (lf 1597573)) (lf 12953460911) (lf 12839492374438441811996) (lf 70927023808609)) (node (node (lf 11879440521) (lf 1144024267119116318) (lf 11879440521) (lf 11879440521)) (lf 35738222026797) (lf 13134604257418583777316) (lf 3473717)) (node (node (lf 121506572230797) (lf 103363220307976) (lf 121506572230797) (lf 121506572230797)) (lf 1597507) (lf 139104396091627) (lf 3539327)) (node (node (lf 128105521225897) (lf 108863462883376) (lf 128105521225897) (lf 128105521225897)) (lf 15101206733) (lf 8658034793) (lf 109964250415148))) (node (node (node (lf 1105927) (lf 1117018065000661092) (lf 1105927) (lf 1105927)) (lf 11363716799950966136868) (lf 69825498701911) (lf 141304224751857)) (node (node (lf 115459056910483) (lf 9371909854331165917228) (lf 115459056910483) (lf 115459056910483)) (lf 106115557187741) (lf 6912794663) (lf 3342663)) (node (node (lf 11208532131) (lf 96766553096206) (lf 11208532131) (lf 11208532131)) (lf 128107132035209) (lf 8523669551) (lf 1035935126880305176)) (node (node (lf 26941055082509) (lf 129755660517446) (lf 26941055082509) (lf 26941055082509)) (lf 14765695186) (lf 17114816731) (lf 1135014320159031342))) (node (node (node (lf 1122313) (lf 8264916047727113371672) (lf 1122313) (lf 1122313)) (lf 104465954029718) (lf 9371954918371161194702) (lf 3211529)) (node (node (lf 1677910025) (lf 1144046259633373248) (lf 1677910025) (lf 1677910025)) (lf 9298023808194401697964) (lf 132506789404873) (lf 3457381)) (node (node (lf 125905692598437) (lf 120957285662756) (lf 125905692598437) (lf 125905692598437)) (lf 1925315) (lf 1153054011328954544) (lf 131954482839580)) (node (lf 12684992653) (lf 5839167513) (lf 141304224768221) (lf 1008913531397734458))) (node (node (node (lf 1206988891270258698) (lf 8264852999531353325596) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 16711688377) (lf 141302345490653) (lf 3162395)) (node (node (lf 981871590655615122) (lf 8265105231896812109908) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325167) (lf 9150666052578913616040) (lf 3408249)) (node (node (lf 15503581351) (lf 120960238452816) (lf 15503581351) (lf 15503581351)) (lf 6375989263) (lf 8389566549) (lf 878304193193394216)) (node (lf 11879702671) (lf 14832853203) (lf 9445872513899808129212) (lf 116561655914580)))) (node (node (node (node (lf 1597587) (lf 131955758227542) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 139103322218709) (lf 70926889590849)) (node (node (lf 14026907785) (lf 1144024267790204968) (lf 14026907785) (lf 14026907785)) (lf 68723570860085) (lf 134706081112293) (lf 3424567)) (node (node (lf 120958896808090) (lf 1146892) (lf 120958896808090) (lf 120958896808090)) (lf 1859779) (lf 132507057823917) (lf 123158389325835)) (node (node (lf 8560081976655523119240) (lf 127555160834096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16174948553) (lf 1153058410180968632) (lf 1035935128222482476))) (node (node (node (lf 4764803079) (lf 1117019164512288870) (lf 4764803079) (lf 4764803079)) (lf 1098981675520925860) (lf 69825364451359) (lf 141304224686273)) (node (node (lf 5704687645) (lf 7822284277342989189172) (lf 5704687645) (lf 5704687645)) (lf 139100906021045) (lf 127558852821190) (lf 3211601)) (node (node (lf 1859747) (lf 127552879132686) (lf 1859747) (lf 1859747)) (lf 127556839325832) (lf 1648386739695894574) (lf 1144021517937393688)) (node (node (lf 59926672416781) (lf 140751448047696) (lf 59926672416781) (lf 59926672416781)) (lf 16376365269) (lf 2072701) (lf 954870335466537012))) (node (node (node (lf 1188972293469052932) (lf 963880281621315608) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 8120639541) (lf 1843297) (lf 3195149)) (node (node (lf 12349284502) (lf 1144030867007455316) (lf 12349284502) (lf 12349284502)) (lf 4362592303) (lf 136905372803301) (lf 3195245)) (node (node (lf 6641602578041397330052) (lf 122057602613296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15906513101) (lf 2056437) (lf 878300893987373086)) (node (lf 130304007577765) (lf 8120967253) (lf 139105067049149) (lf 1135014320964337722))) (node (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (lf 1531963) (lf 140752589652176) (lf 3408169)) (node (node (lf 1286173) (lf 1117024664016584800) (lf 1286173) (lf 1286173)) (lf 96718788228421268288241712) (lf 15906726115) (lf 3539321)) (node (node (lf 57727112224777) (lf 140752253354076) (lf 57727112224777) (lf 57727112224777)) (lf 14027448463) (lf 16980582645) (lf 963877533915988008)) (node (lf 26941189365801) (lf 16846151899) (lf 8658083935) (lf 126457260564582))))) (node (node (node (node (node (lf 155653) (lf 963886881576763476) (lf 155653) (lf 155653)) (lf 1369129474381430824) (lf 1810525) (lf 1153061709118423230)) (node (node (lf 11745353871) (lf 9371909845535072895004) (lf 11745353871) (lf 11745353871)) (lf 16845873339) (lf 1876069) (lf 3178801)) (node (node (lf 51129237069837) (lf 9372081019704308629600) (lf 51129237069837) (lf 51129237069837)) (lf 106115557171377) (lf 1941613) (lf 3416479)) (node (node (lf 92919941079177) (lf 108862657576996) (lf 92919941079177) (lf 92919941079177)) (lf 184724396580942) (lf 16980549845) (lf 1116999921246863400))) (node (node (node (lf 2483101701) (lf 131956429316192) (lf 2483101701) (lf 2483101701)) (lf 12953460905) (lf 9298167940976811344076) (lf 141304359002337)) (node (node (lf 114361021612172) (lf 9150548923247225389096) (lf 114361021612172) (lf 114361021612172)) (lf 35738221912093) (lf 1062977070778040484) (lf 3375425)) (node (node (lf 122606218043535) (lf 108861046964236) (lf 122606218043535) (lf 122606218043535)) (lf 7896134315035445444742) (lf 139104127590573) (lf 878300893584719896)) (node (node (lf 102266259734690) (lf 120958896275516) (lf 102266259734690) (lf 102266259734690)) (lf 14698602707) (lf 8523849851) (lf 878300895061114926))) (node (node (node (lf 9597689991) (lf 139654083887171) (lf 9597689991) (lf 9597689991)) (lf 1396149973103722518) (lf 140202833862871) (lf 9482770506747171700928)) (node (node (lf 5838725143) (lf 1117002671636545600) (lf 5838725143) (lf 5838725143)) (lf 106115557073053) (lf 66527500755045) (lf 3195229)) (node (node (lf 55528894341157) (lf 103364428267546) (lf 55528894341157) (lf 55528894341157)) (lf 1679555) (lf 141303419347121) (lf 878307490923020316)) (node (node (lf 11068532865974057410596) (lf 129757942218856) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 122060220809414) (lf 68726792364093) (lf 131954483036212))) (node (node (node (lf 7379454317793297612932) (lf 8265096191712208519192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8120639513) (lf 8657838175) (lf 3162383)) (node (node (lf 32437673631771) (lf 1117015866312949856) (lf 32437673631771) (lf 32437673631771)) (lf 12953575611) (lf 128108474212521) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 1704016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6376005711) (lf 137455329886418) (lf 1008913529518686238)) (node (lf 130304812884109) (lf 1794139) (lf 139104664527069) (lf 1008913531800387648)))) (node (node (node (node (lf 548871) (lf 131955624009812) (lf 548871) (lf 548871)) (lf 106114751783081) (lf 68725718556701) (lf 70927023841401)) (node (node (lf 9597722761) (lf 9371720695450234617886) (lf 9597722761) (lf 9597722761)) (lf 1126004373065261210) (lf 13134604257418583777378) (lf 3326257)) (node (node (lf 6241624093) (lf 1114120) (lf 6241624093) (lf 6241624093)) (lf 1153027620231151792) (lf 1639370194860933164) (lf 3383707)) (node (node (lf 101716168319113) (lf 127554355527716) (lf 101716168319113) (lf 101716168319113)) (lf 184724396580942) (lf 16443416757) (lf 878300894926897196))) (node (node (node (lf 9463472261) (lf 1144037463741677664) (lf 9463472261) (lf 9463472261)) (lf 8855301943827497320616) (lf 1826911) (lf 141304358904033)) (node (node (lf 221203) (lf 8265096202707324796972) (lf 221203) (lf 221203)) (lf 68723570810909) (lf 1892455) (lf 3547567)) (node (node (lf 999903581552459926) (lf 9445669791436188024844) (lf 999903581552459926) (lf 999903581552459926)) (lf 128107132035271) (lf 9298240007368015970476) (lf 954870333587488792)) (node (node (lf 128655344124066) (lf 140750105870396) (lf 128655344124066) (lf 128655344124066)) (lf 6241820755) (lf 16980599003) (lf 1035935128356700206))) (node (node (node (lf 13355835527) (lf 1144052856904466556) (lf 13355835527) (lf 13355835527)) (lf 1564839) (lf 140202699612319) (lf 3547567)) (node (node (lf 14429659287) (lf 9298167925027583557696) (lf 14429659287) (lf 14429659287)) (lf 139100905971885) (lf 132506789404901) (lf 3318163)) (node (node (lf 125906229436579) (lf 96768029491236) (lf 125906229436579) (lf 125906229436579)) (lf 1794255) (lf 1153054011597586608) (lf 1008913529384468508)) (node (lf 12684992677) (lf 999917328870719638) (lf 114852565098911132447113276) (lf 878307492936286266))) (node (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (lf 16711622837) (lf 70925010313297) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 139654084493438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12819325087) (lf 136904835670185) (lf 3391859)) (node (node (lf 11745435815) (lf 1933420) (lf 11745435815) (lf 11745435815)) (lf 647239) (lf 8121131093) (lf 1144021518340046878)) (node (lf 3288719375) (lf 8255168603) (lf 9445872513900345131228) (lf 1116999922857476160)))) (node (node (node (node (lf 1335431) (lf 1008923977362178134) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 139103322218715) (lf 70927023808577)) (node (node (lf 14026924169) (lf 1080990365010149406) (lf 14026924169) (lf 14026924169)) (lf 35738222026781) (lf 130307766132963) (lf 3522869)) (node (node (lf 121508719730843) (lf 120955406614536) (lf 121508719730843) (lf 121508719730843)) (lf 581699) (lf 139104127639781) (lf 107213926793227)) (node (node (lf 128104984289417) (lf 114361021104176) (lf 128104984289417) (lf 128104984289417)) (lf 16174948557) (lf 13872528070710125199416) (lf 954870334929666092))) (node (node (node (lf 1006706695) (lf 1135032463510175844) (lf 1006706695) (lf 1006706695)) (lf 103916265447589) (lf 53332690001951) (lf 141304224751841)) (node (node (lf 3557007385) (lf 9150593961442522431532) (lf 3557007385) (lf 3557007385)) (lf 139101174472891) (lf 13208337187768711561254) (lf 3162443)) (node (node (lf 1351843) (lf 103363622961166) (lf 1351843) (lf 1351843)) (lf 127557309112518) (lf 1648386739964526670) (lf 131954482806808)) (node (node (lf 59926672416805) (lf 120960238452816) (lf 59926672416805) (lf 59926672416805)) (lf 134155184283858) (lf 17114816699) (lf 878304193998700596))) (node (node (node (lf 9740061028098481635332) (lf 9150359763266782461976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1515577) (lf 8265145767599913156766) (lf 3227913)) (node (node (lf 204809) (lf 9298276011418640646208) (lf 204809) (lf 204809)) (lf 9298023808194401697948) (lf 132506789404841) (lf 3539301)) (node (node (lf 125906229469349) (lf 122056797306916) (lf 125906229469349) (lf 125906229469349)) (lf 1925339) (lf 9445818463007429755056) (lf 1116999920441557020)) (node (lf 15906349229) (lf 8120967255) (lf 141304224768189) (lf 1035935129162006586))) (node (node (node (lf 9887652997285959254020) (lf 9371657643955939688476) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12416524441) (lf 141302345490641) (lf 3195163)) (node (node (lf 981886983952629915) (lf 9150548947436481200212) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325151) (lf 1925227) (lf 3424633)) (node (node (lf 1384489) (lf 122059750096976) (lf 1384489) (lf 1384489)) (lf 647183) (lf 8389566517) (lf 878307491728326696)) (node (lf 11745419407) (lf 16846135515) (lf 9445872510601273245884) (lf 117661167542358)))) (node (node (node (node (lf 1597603) (lf 1117010368419266646) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 123709890928797) (lf 70926889394241)) (node (node (lf 14027202701) (lf 7896161319033439420456) (lf 14027202701) (lf 14027202701)) (lf 68723570860061) (lf 130307766132901) (lf 3473719)) (node (node (lf 120958896808076) (lf 127552744914956) (lf 120958896808076) (lf 120958896808076)) (lf 12027736550504854511682) (lf 139104396091597) (lf 878287699444989976)) (node (node (lf 8560118009301034123400) (lf 129754184122416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16175079633) (lf 140754200461496) (lf 131954482970668))) (node (node (node (lf 1543626759) (lf 1135033563021803622) (lf 1543626759) (lf 1543626759)) (lf 134153036562613) (lf 69825364418591) (lf 141303956250849)) (node (node (lf 10182981046451145162756) (lf 1144024268595511348) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 103916399599773) (lf 127558852821158) (lf 3244369)) (node (node (lf 1351717) (lf 1261594) (lf 1351717) (lf 1351717)) (lf 127557309112456) (lf 141303419347177) (lf 878294296783290396)) (node (node (lf 33538124849165) (lf 122060555403356) (lf 33538124849165) (lf 33538124849165)) (lf 1761367) (lf 70926889607277) (lf 963877534721294388))) (node (node (node (lf 11342651529) (lf 1008916277895102488) (lf 11342651529) (lf 11342651529)) (lf 4362543145) (lf 6510338141) (lf 3244301)) (node (node (lf 101165338640520) (lf 1008923977697722454) (lf 101165338640520) (lf 101165338640520)) (lf 4362592287) (lf 132506789388489) (lf 3309933)) (node (node (lf 8412526040113757855906) (lf 127555160834096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15906611405) (lf 2007267) (lf 878307491057238046)) (node (lf 130304812916909) (lf 6510256153) (lf 141304224719085) (lf 1144021520219095098))) (node (node (node (lf 9961593097067773902854) (lf 7822284264148849655836) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1414197357364871227) (lf 6913040483) (lf 3424553)) (node (node (lf 1946378253) (lf 1135039062526099552) (lf 1946378253) (lf 1946378253)) (lf 11806492703664705601592) (lf 16846266603) (lf 3187075)) (node (node (lf 57727649128457) (lf 127558247841886) (lf 57727649128457) (lf 57727649128457)) (lf 14966972615) (lf 16712114405) (lf 1008913530189774888)) (node (lf 35737416622121) (lf 14967070875) (lf 14093889002893577273406) (lf 16107765955))))) (node (node (node (node (node (lf 90119) (lf 1008922877850550356) (lf 90119) (lf 90119)) (lf 1369129474381414440) (lf 68725718605853) (lf 140754602934462)) (node (node (lf 13892837519) (lf 9371954881531346681884) (lf 13892837519) (lf 13892837519)) (lf 138001394393243) (lf 59930162520101) (lf 3211569)) (node (node (lf 51131384569883) (lf 1144050660901109880) (lf 51131384569883) (lf 51131384569883)) (lf 141300197728433) (lf 68726792478821) (lf 3473789)) (node (node (lf 128104984289447) (lf 114360215797796) (lf 128104984289447) (lf 128104984289447)) (lf 184724396580942) (lf 16980549813) (lf 1135014319756378152))) (node (node (node (lf 106501) (lf 1117015865977405536) (lf 106501) (lf 106501)) (lf 132504104607913) (lf 8265136760400524181660) (lf 141304359002305)) (node (node (lf 114361021612168) (lf 9150593959243499175976) (lf 114361021612168) (lf 114361021612168)) (lf 68723839311917) (lf 1099005867797004452) (lf 3408193)) (node (node (lf 122608365592719) (lf 114358605185036) (lf 122608365592719) (lf 122608365592719)) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 878304192119652376)) (node (node (lf 128654538801314) (lf 122058407919676) (lf 128654538801314) (lf 128654538801314)) (lf 14430134419) (lf 8389615675) (lf 878307492130979886))) (node (node (node (lf 10134560903) (lf 139654084452478) (lf 10134560903) (lf 10134560903)) (lf 1564857) (lf 123710025162911) (lf 9482770506747171569856)) (node (node (lf 10268893331) (lf 1144024269400817728) (lf 10268893331) (lf 10268893331)) (lf 139101174472877) (lf 57731273498665) (lf 3277149)) (node (node (lf 88253503491431971867082756) (lf 114359544709146) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1794253) (lf 132507057660081) (lf 109964250284060)) (node (node (lf 11879686309) (lf 9445777915210640457808) (lf 11879686309) (lf 11879686309)) (lf 122060220809366) (lf 114852675792889672658419804) (lf 1116999922052169780))) (node (node (node (lf 106507) (lf 9150539907251877609496) (lf 106507) (lf 106507)) (lf 12953526453) (lf 70925010329681) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 1144037464077221984) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575599) (lf 136905372803273) (lf 3309935)) (node (node (lf 3154452519) (lf 1802332) (lf 3154452519) (lf 3154452519)) (lf 663631) (lf 2007157) (lf 131954482855966)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 139104664527037) (lf 1026927930309902400)))) (node (node (node (node (lf 1204357) (lf 1117009268907638868) (lf 1204357) (lf 1204357)) (lf 11879702697) (lf 12839366271999406669852) (lf 70927023841377)) (node (node (lf 11879440525) (lf 963880282023968798) (lf 11879440525) (lf 11879440525)) (lf 1548349) (lf 13134568226422340206628) (lf 3391797)) (node (node (lf 51131384569869) (lf 114358336749576) (lf 51131384569869) (lf 51131384569869)) (lf 1153027620231119024) (lf 1639378441399517228) (lf 3408255)) (node (node (lf 128105521160357) (lf 129753378816036) (lf 128105521160357) (lf 128105521160357)) (lf 22549364817) (lf 9298276040562678857908) (lf 878304193461829676))) (node (node (node (lf 11074084997) (lf 1035953271707844708) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 69825498701915) (lf 141304358904001)) (node (node (lf 14161207443) (lf 9150539918246993887276) (lf 14161207443) (lf 14161207443)) (lf 106115557187765) (lf 7047274567) (lf 3162439)) (node (node (lf 999903581552459918) (lf 1163278) (lf 999903581552459918) (lf 999903581552459918)) (lf 114912455614601) (lf 9298226494919463764140) (lf 963877532842246168)) (node (node (lf 1417261) (lf 120959567364166) (lf 1417261) (lf 1417261)) (lf 761941) (lf 16980598971) (lf 131954482987054))) (node (node (node (lf 13355901063) (lf 7084252369413516525592) (lf 13355901063) (lf 13355901063)) (lf 1564823) (lf 140202699579551) (lf 3383707)) (node (node (lf 14429642899) (lf 9371954901322555981888) (lf 14429642899) (lf 14429642899)) (lf 139100905971869) (lf 128108608659657) (lf 3375461)) (node (node (lf 99517413531813) (lf 1343524) (lf 99517413531813) (lf 99517413531813)) (lf 1925327) (lf 1085497268139327664) (lf 1026927927893983260)) (node (lf 11611185293) (lf 6510272597) (lf 114852675792886373586534460) (lf 109964250529850))) (node (node (node (lf 1206980094170578948) (lf 1144046256949018648) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12953526441) (lf 8657838161) (lf 3227925)) (node (node (lf 102814874558611) (lf 1144050658216755320) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 15503532199) (lf 2097280) (lf 15503532199) (lf 15503532199)) (lf 5302181903) (lf 8121131061) (lf 878296496611885096)) (node (lf 11879702695) (lf 6376087579) (lf 9445872513900345131196) (lf 1135014321366990912)))) (node (node (node (node (lf 1597575) (lf 1026938375871692886) (lf 1597575) (lf 1597575)) (lf 16174686383) (lf 139103053766869) (lf 70927023611969)) (node (node (lf 14027202703) (lf 7084360464600666636328) (lf 14027202703) (lf 14027202703)) (lf 68723839311931) (lf 128108474425509) (lf 3359031)) (node (node (lf 121508719730829) (lf 127552476479496) (lf 121508719730829) (lf 121508719730829)) (lf 1630403) (lf 139104127639725) (lf 107215269134347)) (node (node (lf 6789194545579406164104) (lf 120958090969136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 132506252353737) (lf 141303956283625) (lf 1008913530458210348))) (node (node (node (lf 1543577607) (lf 1144039662764933220) (lf 1543577607) (lf 1543577607)) (lf 134702859460773) (lf 69825498701855) (lf 141304224751809)) (node (node (lf 5704491033) (lf 9371954890327439704108) (lf 5704491033) (lf 5704491033)) (lf 103916399665325) (lf 128108608643271) (lf 3195211)) (node (node (lf 15235063971) (lf 120955809267726) (lf 15235063971) (lf 15235063971)) (lf 114362699792520) (lf 1648375744579616814) (lf 1116999920173121560)) (node (node (lf 33538393350157) (lf 122059750096976) (lf 33538393350157) (lf 33538393350157)) (lf 16376307922) (lf 16846119099) (lf 878307492533633076))) (node (node (node (lf 1188963496369373188) (lf 7084360455804573614104) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4362543157) (lf 9371954918371161129118) (lf 3326217)) (node (node (lf 3825410057) (lf 9372062987713613070400) (lf 3825410057) (lf 3825410057)) (lf 9298010295745849426076) (lf 136904835915977) (lf 3457383)) (node (node (lf 125906229502117) (lf 140748495257636) (lf 125906229502117) (lf 125906229502117)) (lf 1053962173398220994) (lf 958563) (lf 1135014318951071772)) (node (lf 15906218125) (lf 6510272537) (lf 139105067180253) (lf 131954483085370))) (node (node (node (lf 11611119757) (lf 1080956280014962716) (lf 11611119757) (lf 11611119757)) (lf 16711622825) (lf 141302345474257) (lf 3195173)) (node (node (lf 981886983818403986) (lf 9150593983432754987092) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 893035) (lf 3449251)) (node (node (lf 26940786647049) (lf 140751448047696) (lf 26940786647049) (lf 26940786647049)) (lf 14027448519) (lf 7852564533) (lf 109964250382376)) (node (lf 855780697969049742) (lf 14832853147) (lf 2089087) (lf 123158725681248)))) (node (node (node (node (lf 873787397950718084) (lf 1144031966183538774) (lf 873787397950718084) (lf 873787397950718084)) (lf 12953460909) (lf 139103322218701) (lf 70926620958785)) (node (node (lf 14027202697) (lf 8265096200508301541416) (lf 14027202697) (lf 14027202697)) (lf 35738221977645) (lf 134705812644005) (lf 3359035)) (node (node (lf 1302559) (lf 90169349013516) (lf 1302559) (lf 1302559)) (lf 12027664488512300269574) (lf 139104396091565) (lf 878294296514854936)) (node (node (lf 8560118009301034107016) (lf 140749300564016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8855446076609906966728) (lf 136905574121656) (lf 1116999921515298860))) (node (node (node (lf 2617368583) (lf 1144040762276560998) (lf 2617368583) (lf 2617368583)) (lf 134152768102564) (lf 105785658228184424664186958) (lf 141303956250817)) (node (node (lf 10182981059645553180690) (lf 1144024268998164538) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 139100906021021) (lf 1044962122311188646) (lf 3293521)) (node (node (lf 29140078370853) (lf 120956614574106) (lf 29140078370853) (lf 29140078370853)) (lf 745551) (lf 132507057856721) (lf 878296495806578716)) (node (node (lf 59927477723173) (lf 127558113624156) (lf 59927477723173) (lf 59927477723173)) (lf 6376054855) (lf 70926889492573) (lf 1008913530995081268))) (node (node (node (lf 13490135177) (lf 1117002668952191000) (lf 13490135177) (lf 13490135177)) (lf 4362543129) (lf 53332690051153) (lf 3260685)) (node (node (lf 101165338640520) (lf 1117010368754810966) (lf 101165338640520) (lf 101165338640520)) (lf 8523358271) (lf 132506789388457) (lf 3342701)) (node (node (lf 8412490009117514285188) (lf 1540156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832738445) (lf 2007251) (lf 109964250300446)) (node (lf 103915460010125) (lf 8120868889) (lf 141304224719037) (lf 109964250579008))) (node (node (node (lf 9961593105863866925062) (lf 1080969474154692636) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11585104751533025091610) (lf 15504023779) (lf 3457321)) (node (node (lf 4093878299) (lf 1144046261780856928) (lf 4093878299) (lf 4093878299)) (lf 11806492703664705601584) (lf 1941739) (lf 3219847)) (node (node (lf 89462576903014139050622984) (lf 140752387571806) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13893165199) (lf 16712114389) (lf 1026927928699289640)) (node (lf 35737416605737) (lf 14698569883) (lf 141304358985951) (lf 136352865214584))))) (node (node (node (node (node (lf 155655) (lf 1026937276360065108) (lf 155655) (lf 155655)) (lf 106114751783085) (lf 68725987057749) (lf 140204511576254)) (node (node (lf 13892968591) (lf 7895981169550786134046) (lf 13892968591) (lf 13892968591)) (lf 12819325083) (lf 59930430971941) (lf 3244337)) (node (node (lf 4093878285) (lf 9372081032898448162936) (lf 4093878285) (lf 4093878285)) (lf 869299194305118384) (lf 68726792429613) (lf 3539325)) (node (node (lf 97318121808009) (lf 120957285662756) (lf 97318121808009) (lf 97318121808009)) (lf 22549241934) (lf 16443547861) (lf 1144021519011135528))) (node (node (node (lf 2483134469) (lf 1135030264486920288) (lf 2483134469) (lf 2483134469)) (lf 16174686377) (lf 9298167940976811278492) (lf 141304358969585)) (node (node (lf 114361021595784) (lf 131954818514988) (lf 114361021595784) (lf 114361021595784)) (lf 68723839311901) (lf 1099008066820260004) (lf 3440961)) (node (node (lf 855771350710796430) (lf 120955675049996) (lf 855771350710796430) (lf 855771350710796430)) (lf 8486466154191170060422) (lf 9298240007368016167084) (lf 878307490654584856)) (node (node (lf 128655344124076) (lf 127555966140476) (lf 128655344124076) (lf 128655344124076)) (lf 14698569875) (lf 8523833435) (lf 109964250431534))) (node (node (node (lf 11208302727) (lf 1135043458626453624) (lf 11208302727) (lf 11208302727)) (lf 1515687) (lf 140202833862815) (lf 9482770504547611443392)) (node (node (lf 10671562903) (lf 1080987068756918336) (lf 10671562903) (lf 10671562903)) (lf 139101174472861) (lf 66527500754985) (lf 3342685)) (node (node (lf 88255274378863047984037892) (lf 120956614574106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1925325) (lf 141303419314385) (lf 954870333855924252)) (node (lf 12685025453) (lf 118211594469526) (lf 114852675792889672658419772) (lf 1135014320561684532))) (node (node (node (lf 122891) (lf 8265105198911463276568) (lf 122891) (lf 122891)) (lf 12416622761) (lf 6510321745) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 1144039663100477540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114341567) (lf 136905372803241) (lf 3482023)) (node (node (lf 6912548903) (lf 1818718) (lf 6912548903) (lf 6912548903)) (lf 5436465167) (lf 8389599349) (lf 1116999920575774750)) (node (lf 1433647) (lf 6241869851) (lf 139104664395965) (lf 1035935129564659776)))) (node (node (node (node (lf 1335429) (lf 1135023667417153620) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 12839492374438441861148) (lf 70927023841345)) (node (node (lf 14026924173) (lf 1008916278297755678) (lf 14026924173) (lf 14026924173)) (lf 35738222026805) (lf 13134604255219359170596) (lf 3424565)) (node (node (lf 103914386186381) (lf 96766150443016) (lf 103914386186381) (lf 103914386186381)) (lf 1153027620096901296) (lf 1639378441399468076) (lf 3441023)) (node (node (lf 128104447385737) (lf 103365904662576) (lf 128104447385737) (lf 128104447385737)) (lf 16174948559) (lf 2039929) (lf 878307491996762156))) (node (node (node (lf 11074117765) (lf 131956697751652) (lf 11074117765) (lf 11074117765)) (lf 4094074917) (lf 53332690034719) (lf 141304358772929)) (node (node (lf 14161240211) (lf 8265105209906579554348) (lf 14161240211) (lf 14161240211)) (lf 106115557187757) (lf 6913024071) (lf 3227975)) (node (node (lf 999903581552427150) (lf 90169483231246) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595147913) (lf 9298240007367613317292) (lf 1008913529116033048)) (node (node (lf 33538393350181) (lf 127556637229126) (lf 33538393350181) (lf 33538393350181)) (lf 134155184283858) (lf 17114816747) (lf 1116999921649516590))) (node (node (node (lf 13356032135) (lf 7822194189957278826520) (lf 13356032135) (lf 13356032135)) (lf 1368215) (lf 140202699514015) (lf 3178761)) (node (node (lf 14429708439) (lf 1117024661869101120) (lf 14429708439) (lf 14429708439)) (lf 139100905906333) (lf 136905372803303) (lf 3391845)) (node (node (lf 95119098552453) (lf 114360215797796) (lf 95119098552453) (lf 95119098552453)) (lf 1794243) (lf 1153054011597390000) (lf 1035935127148740636)) (node (lf 15906218149) (lf 8120885333) (lf 141304224768237) (lf 954870335869190202))) (node (node (node (lf 1206988890263601156) (lf 7895918118056491204636) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12953526425) (lf 123710025212113) (lf 3326229)) (node (node (lf 120409073901723) (lf 1144052857240010876) (lf 120409073901723) (lf 120409073901723)) (lf 12819226783) (lf 9150634525732254580904) (lf 3375481)) (node (node (lf 15503515811) (lf 122059079008326) (lf 15503515811) (lf 15503515811)) (lf 778319) (lf 8389566565) (lf 878300894658461736)) (node (lf 12819243183) (lf 14967087323) (lf 9445872513900345000124) (lf 1144021520621748288)))) (node (node (node (node (lf 1335443) (lf 1035945575126450262) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 139103053766813) (lf 70926889590881)) (node (node (lf 11879424137) (lf 131954818482216) (lf 11879424137) (lf 11879424137)) (lf 33539064504365) (lf 130307497681061) (lf 3408183)) (node (node (lf 120956816408716) (lf 84671790792716) (lf 120956816408716) (lf 120956816408716)) (lf 1728707) (lf 139104396091621) (lf 13423370251)) (node (node (lf 8560118009301034123428) (lf 122057602613296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15101206729) (lf 140754200461544) (lf 1026927928967725100))) (node (node (node (lf 2617319431) (lf 131956831969382) (lf 2617319431) (lf 2617319431)) (lf 103366442524836) (lf 69825364451415) (lf 141304224686305)) (node (node (lf 5704687641) (lf 1144024268192858158) (lf 5704687641) (lf 5704687641)) (lf 103916399665309) (lf 127008828350631) (lf 3178833)) (node (node (lf 1368227) (lf 122055320911886) (lf 1368227) (lf 1368227)) (lf 1044949476249747592) (lf 1648386739964330030) (lf 1135014318682636312)) (node (node (lf 59927477755949) (lf 127557308317776) (lf 59927477755949) (lf 59927477755949)) (lf 134155184283858) (lf 9372081034554964132026) (lf 109964250480692))) (node (node (node (lf 1188972292462395396) (lf 7822284261949826400280) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3825639465) (lf 9371950412022486253726) (lf 3178765)) (node (node (lf 10268885128) (lf 9372081002112122585152) (lf 10268885128) (lf 10268885128)) (lf 4362592315) (lf 128108608430249) (lf 3178861)) (node (node (lf 125906229436549) (lf 1441840) (lf 125906229436549) (lf 125906229436549)) (lf 14832771277) (lf 1666398940121808978) (lf 1144021518205829148)) (node (lf 103915728511141) (lf 8120885273) (lf 139105067180221) (lf 1116999922454822970))) (node (node (node (lf 918828892453707908) (lf 1080959578549895196) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711622809) (lf 140752589668560) (lf 3227941)) (node (node (lf 981886983952621714) (lf 9150593984532266614870) (lf 981886983952621714) (lf 981886983952621714)) (lf 70922862567473) (lf 1007723) (lf 3473785)) (node (node (lf 57727649128485) (lf 122060555403356) (lf 57727649128485) (lf 57727649128485)) (lf 14966989007) (lf 7852433461) (lf 954870334661230632)) (node (lf 1450033) (lf 14967070931) (lf 8658083963) (lf 125357748936804)))) (node (node (node (node (lf 872488965) (lf 1026943873429831776) (lf 872488965) (lf 872488965)) (lf 132504104607917) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 96766553849992) (lf 9150539916047970631720) (lf 96766553849992) (lf 96766553849992)) (lf 35738221977629) (lf 134706081079461) (lf 3440955)) (node (node (lf 52228882915343) (lf 96766418878476) (lf 52228882915343) (lf 52228882915343)) (lf 12027736546106338197510) (lf 132507057627309) (lf 878296495538143256)) (node (node (lf 12550791341) (lf 108864268189756) (lf 12550791341) (lf 12550791341)) (lf 6107603027) (lf 140754200363192) (lf 1135014320024813612))) (node (node (node (lf 4764852231) (lf 136355549569144) (lf 4764852231) (lf 4764852231)) (lf 134153036538020) (lf 105785658228184424664121374) (lf 141303419248833)) (node (node (lf 10182981059645553180676) (lf 963880284305670208) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 106115557138605) (lf 127008761233574) (lf 3342673)) (node (node (lf 55528357437477) (lf 127553684439066) (lf 55528357437477) (lf 55528357437477)) (lf 876635) (lf 132507057856689) (lf 878300893853155356)) (node (node (lf 59926403915789) (lf 129757136912476) (lf 59926403915789) (lf 59926403915789)) (lf 52232641372183) (lf 70926889492541) (lf 1026927929504596020))) (node (node (node (lf 13490266249) (lf 1144024266716463128) (lf 13490266249) (lf 13490266249)) (lf 8120705081) (lf 70925010329693) (lf 3293453)) (node (node (lf 12349284488) (lf 1144031966519083094) (lf 12349284488) (lf 12349284488)) (lf 4228341791) (lf 136904835899593) (lf 3162479)) (node (node (lf 8412526037914533249156) (lf 127555966140476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15906480269) (lf 2056419) (lf 954870333990141982)) (node (lf 130304812884133) (lf 8120967193) (lf 141304224653533) (lf 954870336271843392))) (node (node (node (lf 9961593105864873598986) (lf 1144024266984898588) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819341499) (lf 15504007331) (lf 3522857)) (node (node (lf 6241361947) (lf 9298276029010826690656) (lf 6241361947) (lf 6241361947)) (lf 11806492703664705568816) (lf 1925347) (lf 3375485)) (node (node (lf 89464347826477860678582308) (lf 96768029491236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14966972559) (lf 16712114357) (lf 1035935127954047016)) (node (lf 1369121227842879528) (lf 16846119067) (lf 140754603163870) (lf 138551888470140))))))
set_option maxRecDepth 524288 in
private def p17816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac555423f8b1208fa557c0ab01f61a82556c13909492aae0ac815d093e08ea554c3f30ac613ec1aa4aa78a5214b42ef85508cc707242944053950e198c0294a9b86e22a6a53ac26b0b35155e53a8556954b09ac11d4a7b94f6292a551c4fd03920692550c65b0ca6297a54fc3fd0ac52a761ad852514df178c2ea83f314de158a32cc01f0212034c32c806494eb29d45254a9b823e01ea54cc35b0bbe149254bc65700e5181e17685b30c0d284624c8a108dab1b541214a9583ce07fa543c373150d2816502866688b70f9422d4a93949a0192548c1e710a50a2e174828a951f160c2f74a8d8d5a193a175c5b505d52a2e4ea807a88b7116c2064a89804605d402b4a878066277a073c3e701cd2a161f38a7d815603a253cc4ad06391a5e34b89d6943b007c0324861806601ea381c37d00960222380c02500dd1bf6037800100f91bee1de806c8deb07ac4eb46ed89ea07ac29b46e780920c5437240618742018236fc36114f91aae1b083868d4301a450e431f8b160ed218dc3df10c103ae03480ea81d301a407440e780d2039a189c31306350c76189831e81cb01a4072407f80ce01fa03dc06700f501b6189831c80cb0194036407180ca01c2039c06500e519fe355867e8d331bd434c466f8d4219ba335c6a10cd50d0637e83408ceb1bf433a46d18dce1b42340c6e70d011b3e38187008d931c0c36746c18dda1b02357c6ed0d5d1a6e37d869a8d6b1bec36f46b38df61b221a0c6b506811a6e359834084871a6c12146998d32090a4ebc36d00ce275a1e2c3a50789283613a8a0c844b18b4112430f84c20c3a194c315065106462ba8190864f0c541934323862a0c8a240c3190901282e3188a0a90a7073c4294a69838a0572522c06f0cb3196437e8a6887e70fcc53c46e5805a2912365c6cb0dc92a0e2fc8536950316b40d44045808a2a0253ec06514f92a06023825094ff13d429b46eb80421baa53ec01f14f91956350865494fb01b4330c6610d421afc1c34a7b8cb21bf432886eb81a6015234bc1e70349155e01c8a4282c7090c2ab86eb0d2d056e0b1800f02b529e61f885628ce71bf43394a7782f6016253ac65114e71bf432c4a7182a20662537c31706a929b64d185bd135529ae1f7842494d3194402a42eb85d60a2a3c4c76d0f1e07ec3c44a67839a299609981a88d171a843454a6386d62582530c3ad081927364e6826f049a0c1a336c6ed0cd9297e06980598042016252ec13302bd296e2a3839c94b309941834a5780320d5252ac3190ac5294e099815894a309bc1834a4f88be103a006c00d01e9293635086608d871bf43614a4b803e01ba524c38d040a291e34486bc948b04cc00e4a43803e015a079c28101e5177623389648ba7174c2ee8562895315f425449ef82ee27ba520c85f07be23b251fc1cb147b04cc0ae4a3b80de27442864a3988ce25da4f6c01f02f627b2344c6cb0d110cf635f86c7070a0cf42064a37801a28d61af807693cb0d6c4f246db8d961b6a519c27301b928c61a6835308a50f1606683c493eb0bb44fa4a2f84d208ea516c0550cc7198c37d864e945701bc514c385144f198435086be940b015c329c6ed0ca51c2650287088db31bf436c4a2584ee276a50fc4e7143d288e173862d061928861248245024d1c2e3858708943f09d42cc4a1d87da047c0724a1b849a0c3250cc6710cad285e27583b0942b0e841e347078d5e1bb433346a98d521aac383468f8dea1a3a34ec70b0d39134e2698a1382da12f2508c4930ac5283e13a88a4941b13842cc4a0b84ea15e427385988d2713740b0422584da0b9c11283088c97192c3494a098b5217fa503c0ff1275281638586ee8cfb1b9c33e4a038a3a11fa500c6a70de71bd437949ff8b5217b24fec67d0dce1bda096c68d0de104a6094824d025927ee110855293f316142f749f78c961aa236ac6e70da91ba62bf826b0b31193632686e90aad1a36381868c93eb16cc30146958c9a1a54121467b8dea19ea452c5790b31228e1788604914316cc2b1489f8b4a09ea44ac13f02fd21ae2d4860090a713f42f9c1330349036e13980da8be3214c1ec884e81b7032c06d44a987420ed2251c3f501e111fe2f985590be10c3e12f8259112905be0b7847f0975037e251855b0951035e06f824901ad0c2e1878245061521a62c384a08c5f18bc173860290cb092c18443b984e2167a192c31506490ec613a859e833b0ec42ae83b883330664123819c90c7218c4328869079a21aa44ec2770b3d226e13b859c90cf219c45188a5079a227a433c86711420f3c44e486787a60f6444d486390c2219c1e7886290c30f4c1ec886082e305c44f9c47d097527c62bd859693df009c0d889ed80de27ae0ff89e98cb21bf434246e38cba1b1637186c493cf008c0bc805693cb13f41aa49e383aa14a24f0c03f13bf07ac03e406f80ca01ba4eec03900ad276e2bc859a80fb019c03e49d984de0c32375c7030dd51ab637d86ac93af00fc03e462385e616a431149d58df6198a338c6fb0ce1274e33986fd0cc9274636d86cb0cbd19de37686768ae3101c2b885c88c47111c3118602939f0bb42d9828a80c309cc06583c7030a036c1bd804900c20c924e6c26f01b9272e0b884be939308644e3c07503c9064612a8143053a08c20c2c0cb0789053e0c8818504a105260a4814f0039) (ReplayFast.packedGroup 6 0x2c72259c4c5096511ce1bb847295fb072c59e4a8581fe2a1208ac35d02290b061608b7a941b13f459f448189fe120242dc26910b5149e2c28afc8197032c50a44bf8af6283209ac35b16d504c618a83548027064c29f802d0936056c0ae8131026a149c2ef84bf00262e6a25fc32f097e29d42764b9b80c628942784b7986f60c545614b3b8b12128253dc02d16f1278600f8a7a84ff18cc51241ef86c22cea0d1c1c704fe07bc0d14707807e0db438389e0973300b40c78133172f126c0ae427784ee166a5cac01b03492e4e1bd8354958f104c1aa4a5589fa2b1a337c3550cab0c5c52a433d867a195433780ba972315f42cb4b8f837e2d72358c6b10caa1baa1b4c03906d12e36430865a9717008406980ba9517119c58a8109075a2a2a175c4fd034903be07782ea8ccf00cc33389de8df70e841e1412d96fa04b4566436986d21bea5c4c0cb01b12e1e2d285c88b17162c5174b858ad2132444fc2610b251a7634e889e970705940bf4b8193ee0bea5bfc4e707612df62b6823096f7099411cc58504712de60c3815c96ef15e42cb4b758c1e2dce2d185fa96e30ec40af407b93aa002c03d466986e619a2335c66b15612afe00f8033157e015a01ec03b007a1a625b7c26b0afe08e25b6c5430bc214aa5b5c5e90a552da618a8317166d226e2be889a8e0f1c1c53c419782da065a119c2c30615062e0168233031605625b3c45908a92d960ff825b04012d560e888c2822b04545aa4b63822201da559c02715652a361b3803302f62a325b0ca8713aa1adc57a4b5f803e2d760378b5b94e61ae457a45e78bce158a502ca05150d03ce1fa811301e52d66119818d02b1199e33388618ca61baa1b8c37110c11a0e34181fe96ab00bc5aa4b5783a201da5aac1dd00ed2d4e572838c8a6709a411b443f80961af421f86cb067e14ca334c66900f9193e2bf8a2e80ab193c02a46698cd21b2c29b4b51802605bc1924b4f805a29a2196c375065a2d360248324969711f425c4b498346005c07a4a8d870e2b9452149dd807227745468a78968f072c2f94183830604c40ac4b4583be13f459e4aeb893e125c2b1443f86fa1af435b86cb0d6610fc21e811d0776022419481e7095614e21c5c45d07150d161a28aea96870cec1ba83388967059c23d84b296830d941c44a578502069a142c3ff050a295a59fc1cf14c91c3e38785fa967b04cc14081a8967700e418e4ae3837201ba549c5af0c01297626581708d8f103c54986c688e70d6423985410739013e1f7847115c50136026804e944f00940328a270d5528ce02d8a3294530dbc2fc85329167017406b48ab91660f74455487994ba079242bc2110349213643c884d016a215a45cca2900c9215e05988b890ab00cc375484d909a215405c88569673012c1be8322966f032c1e34b358d921bc252bca5701e91afe01983670d7e015245fc033117d2cce357838690f708741854879909a21e405b887a96630d9c1c2405981a60162430c11f10c101660b98058965f041c596c1bb00e5291622382f30c09230e1ae811500ed22fe00f8a448193230446183d3117d031606480c5003928b60198a2d00f92cae25081cf09491b961a786e49653198403748dd89260fca42ec13907e5216e2c5823c90b3216446e885b07a6217246ec3d707aa238a42cc8db10b20f7c46e4b2788c20e2e1b1838a964b00b402f8a5c959b15b456646ff8d3a1bfa47bc353068a01dc00781a891eb0d9c1c348f38402298c3448ae090c702ac43148f1815603f4431cab10d43274c350431b90c60c6c47883d507a223d2478c8f307b623da18dc3dd06360f5c4784b23808a018a206c3ad08192c8627a83650d35110608e83bb08812ba65748388963f06e4286440d82122c54371840c963b00fc18e428988ce0e12143c2870512180258dc5f9087d116e1d6845a868f0d1c1a28281163303d400b81a8962f0e1435c8a73162b0094084806496270a0407a4b1182b2057426c86e88a5f18142ff82450ab2166a293c527068e14ba587c321142a093c25e412f810604ba586c4db09412b76013848715b92c2e4b28b098b7a25aa583c621160b0bc44354b038c1e2c0616e82fa95ff0b6c17d4afd859a28ba57dc367070e19ac03e46038b52180a57cc53d06b20e72527c3e5149d2bde01381bf00dd2bd61b2838695e71aac33589d695e329e4577c6af0d550e0e235838295db13cc2dc852a869b0d34518845105e61802575c3530a51058e12a81629517293419e46bf95ca0e12327ca8b0c9d19ae33586be95d31a6c35b4ae78d6e0e0a572c6550d7d2b8e2ef84228d5f1abc35d4ae18d7a0e1a56fc01f15bb142c4e8806e95b71aac513806e95b307fc03f868393aa1a0a56bc471084d2b462c48ad095ab002402b4ac987f22b22569c03f06da01ea568c15504712b3e0f5807e93bf0dcc4ef4acd84b2164a05dc0bb000e0152325c64b04610bb62d982ed0c012b2e36785c6959314041aa4ac786b614a2562c4f50a152b0e1f789e495830fbc2114abf8ca229cc50e412b848a04aa53cc36b14f12af6009815e809f013c1284abb815602ea534c13314d12ae60d281a902d60ba40fa4ab586be2ad255bc35f03c200bc03b4ab583aa01da559c1b100dd120609c848094eb15fc53a4ab186e2047c03f4aa786b62a9a555c853026606a417481f5048e)) (q (ReplayFast.packedGroup 6 0xeba60dc419075d306610e86489757012c1be8baa982f0df40258b3909a20ca25e2cbc50a191c3e30587ee80fb07ac1b9807c8b4f147430587ec807b0d9436b86b50dba1a2c4ea81eb0dda277c03f820116ca0b745f38439007a169c3874c1586ca27540f586ed13be01fc1008b650b460b745f38439007a1c3a343c2ab0d0d11ae235896298230c641a884a5094e14ec6084c13862e0d0c21383b698230d0c29584a6981f0b94108830c97f30b94109830c97e72dcc48c493d927a245c07f892696e704244b248c38056230a51ac02b14692c861a183510a592b9e31f830c94db10d41708b7294730a6c5c347458e8a00724afc05d0732029a06ec05101b9222e130888a927f005c0d5491b88c228e2442c95d12ca041449d4883812224e2440c91b127e04044af45c18b8229b44d445c18b8216fc4df487190e220fa439c26901b121c6264878090df21bc438888108762212438c4350866220a437c87110de10c44394a7982d6020c5fc45c7807e171c53c43fd89fa073c50681330a5214ac24f8497168616b432a856307fa0d524f8c3f51129165e2cb89f10af21492180c14d06012b56134823c959716bc2ff4abf8ada2b34557cacb0de11a1e01186850d0e19d43298ad4834f13f40d349d38b6a0a2a45ac487137919be3378968916315842af8400915f15642af84a6912b0c5444a466f8cde25aa44ac37506a919be243894c8497092c12281948a23175428885e30cdd05e60bc8abe8dff2d6c5f946af96422b9a2e3c6af11e90dc655789d306e102ee329866d017509f62d285c70dfe09f22adc4c90282156a445c16503f22252180c26704710bf60a68b6e84830c0412082fc9113189c5fe439d86f20e72443c887115e222421d88b4910f22c44438431111522c6219843511613036123824f01b9302e0ba817b1315232e30988ca973700945cd46ed86e61bb25d4c271175104be063812e887f0dbc21f40bb804202ea604c5af06a929862338a608d7f008423380d30d7d301e0128bbc91ef124c47b4c0580662b9219ec02108ce034c19e4c038366051a58fc4f5163d27be0f589ee959f0dcc5674a6583962992600c2c317ff0ac40d44bad975a05725fec2f10c012fd65fa896a97f70ba40d44bf985de07d2465c60b0c22232a5fac1bf037225fa341c96b123e06cc48e407d8d0601f222dcb150212116a358c0390d620da2206c3e508c2103242ac65310a92e4e5398bf487f70fec18a8b9297ef078c461433d875a0cf25fac6b911e92fce0818a1c97e30d941444073803e01ca027c35b009d2ea631e84d90b31156e30c8ba88977133c2cb859f0ab6091c25d4bef97de06d40d8898097df263c0dd897e97db0d641cc852a95df0eb44d14abd805a2af403140cd874a0334058459b8afa166a0f7caef03dd0c96025837d06491bf635c86b714e6275437e4afb83d62bea430c8610d752fae0f18a3497d301d408d4aa98086007247bc49915510c8e025837d062a0cec1918b5111ed2f9e002800b16412f962dc8a3a97c716242b146e383e2071c3714be1804e2b6a5efc1c112b9237624c88dc97bb121c0de8bdb958a2f1636d8bc497b304840444ae595ca1baa561c37f15852d260138b4895cb2b9457a4b49837e2b6a208c26102fd042e08585c308211b8e1fa81131691116e371845a965b009c5964bd78f1605043cb4bd5828204b2014c0250052247256ec1f11545179e18c834306a214ac56e85288bb317642f34bd3838e069202ac37300a92f46127824701b12d261408b4896eb13f45ba4b4395020a2a098cb4302620ce22f7c5790bdd2f3e0e4852a8cc715141ac866296eb0a0429585e516e929ae2378a6a979b0d141fe8a108bd317a41ad852c96370dcc1f6811f16352f2e4ed859b0afa10a252dc32b06ea296a5e4c54904550c160f8870284570c141154bc78b7e14325dccbb90d962f1635e8af497871ba40af432780920c9a5e0c2b903512d3e25a84808783061c5a7404d809a0f04194450989ea142202ac03300a92efe2df8a3a977b0d9c5944adf837e13d456f4ac1953e03da191c04b0645296e1ab847514b52a5e1ab846f1581277607d8ba1152d13de0bd89dc87d713dc1f5869a9777160425349eb93d62b8a5dcc36517711c06330870097430dbc5d04bb989ea14d2573c36515cd1aa635482fa96d72dac29b4bb785ca0c225dac3bd0fe52ece173860497570cec1924ad595aa0512034c06917552b5e1f78ad6976312041f94baf836e170c286c4f50a1928f601781cd14792eb6164815e97570f9c5904ba9854204b25d3c24501b127f64fe8180846f053413382c9046d2d9e1c38a47948e07fa5b1c0c704a12b863658ae091ef0f1400e435d86ba2d8a370c4f50d721b845a085370bea2d9a006c1d10502043c1a388f7001a01da5d0c06917412e96021804b067124f607d8109127925f602583288cc713f4331445d88ba11ac4be4ba383b604d2554c35b15512e861f6869a973f13f42924b9d8b0e0ed254fc3ff153d0a2e0d4828b03492e6e07d80649733004400d815896fb15642af84a496f7033c1284b7589fa06a45068aac96d71ad435b4a8386de2a0a56ec58109491bf61b386fc870706fc56e41d986ca0e0a009c1d9002504b612c812c825f0bbc0974b3f839e2e6259ec25916f9060e0168182963b0b745ba436d86da) (ReplayFast.packedGroup 6 0x239430e88ef0c8a159c4d582b5059222f443f8409170d052e06c88ed00c222ec02d86f913ee2314472861d04be052c1348aff05f6090444882d903fa22dc449889882970a9415188ef0a4e21fa06cca4111c9016e47283a1118a239430e83d911b22004134885b00b622645c288e70296055c06c405b87a6016c46f406191da239403080db87b22362030c8ed11ca231430e84f107a6237c1ef885f05de01840ad889900b7016c06d415b91da2b34260856d045a097c0ad84c711ce23ac474858708fa297445b81c30d4e1a3c118813b0949018647688c511ca0f7c42f861d09e20f4c46f8acd05de15b412f80610d1a1a94103406183ee13044008231027605dc44c8273032e0182103c8c507be217c177861d04be0bec16c82d7116e22f410382731132067c0fe88a889e323b446288e507be217c177856d0c3a097c37886f90d1a27dc1188aff05f6224416c82d7116e22f40638a33113204f43a642ef853e0a8443f88ef07b223641e984210b060bba180c2cb06010ece2b4859287430f7c42f421784da085c18342ef87660e8446f420787be0f4c42f8b8911bd070e16c82f882cb04f4096415b9176050447684c90ad209842ad88ef038605940ad41c391da22ec2ad88ef028213242b48261051a056e118812d0d22182430e867d11ca23ac23488b702b622a4104851d0341056e47684c91176050409688eb04c215a411886910c3a2394340860903fa056c0e1850303430e6c2a7415b82b6231445d814111da13242b48261040e0a340d0420782b6231445d814111da13242b4826102ca068611886910cfa23ac2348215116d05962ad88ef02821324130829f051e0a7443f88bd1152067c45b84690cfe1be45c286090c3a2394475841f1405056e45d814111da1324241826102e6068445b816502fe19e433f868d0df22cf45c28609040e0bbc0ad898b045213c2177c21f11d5081e146830a834322ec2418173040e06840ad4207828223b4264848302e622520d0c8ed0992120c0b9820705ca22ec0a082ef112a256c55e84f10396067c0d08a6710f6151c05342ef84de2944186828d05dd22564a5898b042613c23a6c19f1151198623488bd0c03067c45b451f83f22e0a229c57b1751113e1f78426889319840384393981218021c7c0b9016a1c8a18dc73b0e7e05043a640e78c5a2ecc11482e70c5a276418d830d049209c41c9844f0732039c224839b10b1039e549839b071e114c0738317112a0f1a227c2290c5a254428f43938c5a08a41c9444b81f6246218dc2e7045218b4186827113b2147c16282c317661804522844f089611342ac8c13063524063e883df0e49113e2d785b1045218b45d9844f120125460e9854e8a3f18b443d43938726147a481c3df0e6124061aa80e70a3f147c2a748fb84ca0afc18448f7872a22d626d83328cd7009c5974555937e22d44c3449182a217ca246c48d0aaa12421c5c66b071523360548852912705ac55246ff86ce28aa372c04315d51b5e47c88fb0c32231a34dc9d509ea1a6c00589de826b13f40e9813481f703ec49d434b83a613f44f2834b0bd11b1e48089030c322332290c5130a420d521a5c3f1069623da362cbff00ed19ce132826d02bd19761a8801b05c6176e17281aa8baf07cc2954539856e06a2280c583075d0bae2e785db0ca907ce2eb85e50ca904de09b81f305d5127e0ea835f09fa14b40178ab7141a04cc51e82bd1845125e0ba8023140911a60b281fb02fd103617b81af04010c9e2fc8a830a720cfc255843d07760c9a1c1c6c306822bb420742ef8c1204b2122c4f5070505c60dc8ac50dae1b744ea8a4d13be0004571404980920cbc03141398366263a094c4fd06be0d52074c26d02d60652073c37707260d52054c16b048a066a00bc1b9002e25aa021c5010506299200bc1b5036206b400b804309fa258c4a6895d0be6126c506849f092e2bf414181e712d209e449d8aeb0caa039c09480a901f62e6c32b867101d22a141f689650272259a094c4fd15fa24ec5068279026604a44b3813912ca05c449686ff121600b45544171951a2bcc48586e712c104e64f28ac306f624b4579896082530fb407d8b9b143229f2073c3f707e6259c2068964808706b427e8017036a06c41ac894d0be6126c506849f092e079c4b4827912ba2bf4141893b15d61954084896702520d2c1f983a707462594073892d02e2010c485801f09ee25f44b0404380861b92073c1031562047c332867301cd04a64b3893b12d222541aa896106f224b40948171023e12b41c7889282130ddc1fb8354802f06b40d881b5184213f45a28951002e14b41ac8a8b129d005e0d681b1036a30845a2895112ba13f42dc85e112aa005c52b84691275005e5a281b1035a06d4610895d12a217844aa85e50b7213f40fb8025021211a449d82810352005c09c813715820bbc032865d0d8a293c4a9812103e911a6084802507ce11a43634b45835a06d4610895d168a24ec506827912ca2a1450c8b9a9847058413385850475308627e85e912b9307e2f08550848b09140fa4b4183aa0baa502c03314091ad60f586d70dba1b6c01e86b50d161af437682010c2a2d0206cc0c501b12b1e0df8a4a883b10745634b6384e21662552c2ef16c515ce2b982a1046115fe2be827684d715fc552423d8afe09ac11e4c1d8836))) (q (q (ReplayFast.packedGroup 6 0x182c30b87ef148a1f8a205c3510686139c27085248613257417b89568567083c1a8801b081609b4404824108160acc0e98351068614ac26e8b208567102c136820f06a2006c32e830905660b140d4440b8816166e10784cf83e60c2a205c20f12da1e143c0840b0f06182c30b87870ef60b9c30284430ef2288c13783d70e39102e120820f0f021e14054850306a20d0c26784d904e21dfc296877d08f615bc24586d10e0a2264138828d05860abc39d87710b4a172c205859b0eed23a605b872691cf1e0413687e891b3186430d8824919b02dc3bb489986a2006c404cbb7080e0c222b9c3510036074c0d2440785c606aa120c96901530c6418a84c10152101c1208809119a22642b984c90ff2284c3ba48cd86320c5425c88388ae7101c40485170a3a02a4260820f06a20d0c18c801b00220d2418a8899099215cc2d48a6f03e627e40b084b90efe017c0cc457392da23643098611119a239c2b9882091cf0c6418a84bd03e62196123886491b30c6418a883d14261e1a466c319062a1f9c50987729133145c18c8315097220b2404c241080e02a42608319062a202425c896d062a20e441d84c90c2e20b43fc88f710412026120840701521304107896d0bae20e4449883b0efe182c1368a231079175e18c8315097109062608319062a090425e82470b3d0ee63c2860f0f0d090626086e9080e02a400d80110f820ee428e8517141e15e40f9815d0f321dfc120813d11b21f9a1dcc4c1015225b441d85d7107a183c1dc87e68baf02a441d840709820d441a185d70fce114c073852c8baf25b418b83150c36208444e8b910e6220241e888170b33110c1e14407898202a418c8315106e12f41238599080d163e2eb883e815302a426083510686165c2c74797898a1e022c7c0a9080f20fc2c8896c83bf16a432a40a98152101c26081df1642283c1fe83991175077e05484c1041e25b428e81df0b1e239c1fe8573872a15420efc407015213040ef879711760ff2112c2550ae5077e46681df0a3a101c054820f12da22f444c82f7044a2dfc1fe4225844a2dfc4234225872a25b45bf88250fd61834112884891cf130c40f86171065237e1a8834303e6074c29648cd841e1304203819901521e5c02f83fd87fa1fda3cbcb7f080f02a4260820f0036004418a87970a3a233426284c710621fdc3748b9102be0ccc26288070fee20cc1a78343072a22f440f842302ee101c4c348cd89820c543ba839906651e5e05484c1041e006c0088b2102ba1e5c466877d09861e0c37488a503e61dbc13881430ee6236614e8980919b130426284c710621ba445287bf04e204f43f281fd12fd1e5e3cb84c50ed902a628c80a9098217c428b820f12da15441cc839b118a1e143c186170ef5231626387fc91770c5402f833691532fbc490891f035e24720dac7fd0ffe182c40040a9897e145c28c84c1041e25b41a8801b062e0c542a888bb117a02a444c81b5115206c40d4828315d612b44c141b5841e130404c808f119a0662054c8bd0982006c0da88a901322d0404780a8917b0c54256899091771e7c3ce87910c2e0e543ca48b786320c5c45d87d90fda0a7430987c7116e212a45dc319062e0aa4152860b0f6a1f2c3f788b78b122282456c8950f0922a618a84ad1245226618a84ad133d17c618c801b00222c442bd84a4841f083c00d821515450ff626187fc841f0d0c2f881c90bce083c1a483fc8dcb20fc41b85d7898e1e022ccc351068622942cc857b0a49083e2f883510036175c3728899041e2f4a449c893107522660ed83510686175c0f9852d063212942bd8589062a12e42a283331131220e3ce8799098e1db216dc35100360c544d789b7110623d416d86b691331e443ba87fd0f6e1fe4263813d13151b960ed8351068607cc29683170dc922563b986190f05224e41c86190fcd222e3ee87fd0c321ffa43fc78102821f0a235c46b12c9217e420883f0c321fa242dc8450c2620fa3d8c7bd0c2a1f222f8c53f039217c23a6c8450c1e21022f8c3510686006c18b85f08de71ff4377c3d30fe51a9639483df0ff91a761a7834916d2115a34bc3c30ec11a3e00f8a2c8d1b16140af4681857a06a233cc1fd0ff6198627187808c0302e43ef42978c021e3c14b87b48c030a44147878a8be314a42958a811421175e1a8834303b6175a2adc7f316d21ca2299c805101a13c618b831507be0f4c3958b37100511f62c084a087430e8440d83d10e690e861e783dd0e590a6e3a187cb05361fb2177c24914350b6e4ea869681ff0f9c07f8a608547161c3c942738502074c58c4269886610d446f42418c6a2d8a11cc9ab036a267211bc93f01e908c60dc807d03d600044f5420b8d1e1bcc2c984870461081e2d485790c3e17b20e5c421151d070e264888a832f28040e1418b820e246201ec03d0a19056e09981cb0315055e2bd84a0829717c41ed83df115903a63d886190f5d030606082db0d29036e10580e881b31a743774061873627ea02dc8ed118a097c03088bb00b61bdc33e80d904d2052c45480db051a2b44473815711de0a9c14a887f117a08dc299889902761324234860082af09a41468ad111ce097c2938301047221fc44c813b0526132433040db829622a403088bb01b223b447281570596162c06d4157829622a447680611176016c37886cf118a) (ReplayFast.packedGroup 6 0x1cf213ac96d0c2e182c3ca87a10736111c23b427186a2006c15781aa8487087c0da830b12da084c16280a301ce0e6c121421f86a2006c1388bf904ea087c0d2427584e22fe41a8801b080e0c32111c351003600440f98a65055a1a4c0ac421386a22e52107c44713e907ce5fa8682836b087c1a8801b04260692054c0a910f60d4400d8857061602a61a8801b180202a2061c82f0a0e2102054c96900c60d3c1a18011018601dc05481b504520c0c11181f303f22d8c452857d08522fca0fcc871105d07ce18c801b0022037c250823502b106d6061896906a2006c0da81f303f2303c0d241f986320c54123826d097a1b920f9c0630a9506d63748271114a0b54171830c8153018c05482290ea1030e031896d058a06d43a88061018506d600c834f055e03d40e8844a81871d443a5875501ce18343ab40a98a961d42031c0a900c6083c2b9830a8153018c10780a904f20c2a054c063041e133c0cf81f30186018c1078351068614ac2a8830b033e018c05480c3036a09d40b98011055a294c6058093122907ce03182e5041e25b41a8834303ea091c43281f303a609e446f852b0506114c5fe8ae70485030e0fc80c300c60c5c15982af16420a0c50842b383f209e61a8801b03a606a2121c24304f220ac305882684f3184430b884a8487211c424860d104907e6107830b00c5072e22587508187166c031c0c303a6030c031827502e6083c4b687e9039607cc59087ed0be21fac30b840b0fc5072e3f48351003606a415988de81870d0c0618011041e018c3c7827502e6090c13c88a900ee06d43f481f90f4a1d343f380a90a0625b41a8801b03520acc3f2852d027e11ec2468b07168616b42f786cd0fde0d740e587eb0bee261c3ef856907561932159c319062e136428b84990fd61fb4450870e84f3006c0088b968487018c13a81b501861e3c3f48173015225b41a8801b0022269c0d7898b162205740d487eb0a2e09e445b40c385661b7c0e78b6f0b96018c4b687ed0fd6185c3f1856704ea098433987e50b4e02a4281819f0e9a0bc43e587e70c0a13740b3847b08861d6c24587e105be1b4406182428b97018c4b682b3039e2dbc2e585a68e9b0c6418a89ca8dbf018c40442b380c6202403187b504ea05cc4b683510686006c00886df02be0acc28c859710bd1b7e03187ed04ea095c0ea81b50152140c1a88343062a19cc3f285250282262c4c18981123a123429e829905561b4c4c287cb0dbe19fc0cf818103d21e92339c06312da0c6428c885f0af61c14595460381c6250a0dac673041e02a44cc8351036a0d0c30185250a7a264c590874d03aa247a3a6c1ad062a2f844c84673841e06d43018b21039e25fa301c1b5041e018c13a860310121f940b9801b002205743c7813f12fd04f65eb813d027e1efa301c20f03e6263c1a4834306320d4453781b51132006c00882650ce6180c4bf41b5841e02a44cc835100360c5c50881b50a462a020dac20f0152266424c806312da0d4418c801b062e1c143a6888b09b2146447581b4911725b403180a9041e266438287fb0e9b083c0548999062e12644b68351069e0d0c18c801909be136c295883f1082182c42282e7114223ec3ea87c30532263c0f182c3123e1d4407a80fa8e0b1f7412084df10bd126e26f87fe852309044764063841e018c4ab424189b61364445406385220bd413a817312da0c640088317002a0bdc0fe824112ba1c1446f849b09322534450817512161d3442f84df04ee018a3a6c4990936004400a84db0a32018c56a82d08e0b0bdc4ae874d0e0a197426c88de91db217c26f87fa91b3186c30e8846919b2364423861d104d102e1cd8550852302a4107896d052226640f982f7134d0a4613a820f12da102c466858511da19542d485ad11de07f44c782910fae184c3ed48ef8e0a1e7428e883e8e0b184c38287a091db0d4400d82cb178123360f9895d04ea05cc159820f12da0d441a1831906920bdc4bf8a6f0c05216e1e788128c0726540ce8602881709d40b9820f12da0d441a18319062e0d242bc8a75144a0acc0f98a6f075e102c17b899512fe180e1d6822f0f71102e2bc8317075e05cc008801508162bbc03184e51015102e4c7891102ea2602159c01b0022126c0af42878c2a1e04583878684eb102c143857906a20d0c18c83170692276c53a8a2504ea1c74537876f075e2332143c2b308160a1c4b6831710b62c1c1788603107e1874411844310320f3c270880a90b725b412082b310b623b4477878309d21ff2477c6130f0e13a440048ed86a20d0c2948705107d216e159840b12da145c42d840b0a46090424c83510632006c18b88eb914206a2159c2b304821dcc3f4886b89d21f72404c51d0fd11dde13a89da89c3160c60d440b856609044b684e108161cee42f84e911151976424860f108d1386159824112da22b43c084e50ee90a1e15984e10ee60d4400d81a5035615cc143851d0f010a1e4b68287077117be1a8834306320d242d68a6f0bdd138612083510632006c1a481ab0ae6197427384e108162a742d685ee8cbb15cc1a8801b03560694159896d0cba0a1c2d3c7eb0fde169c3f4465d86a2006c0d2896d0cba1c14424883f0c1e147442347058c32184c425851d108919762b985cb86a2006c0d58287850e273a179c2f310d513764b687ed0fd6)) (q (ReplayFast.packedGroup 6 0x18c4b681910632107c1048bbb0447207c30e883084130c6418b826d103e18541218834832305644b681911066186430d882f1062207c3fb81d7862a13941ca8332832325b403180df01520a420acc0a900c625b418c81590322129c06f85810e0906460ab80e701521f9416f81910fda107c21087e30fbe08243b98a0b03ad082605487e503221fb40ab8319062e176405480e702ae06443f684210fbe107c3f181d702b202a40c887ed01ce055c20f87e304461ed40a0898105be018c1a8801b0af217b42d687cb052e06ac10489c6844702a4031896d0b0a2dbc2f687eb0b5218443f7419180c60b7c4b580a912da141c3c781910fd6185c11187e2832302a403182df12d625b42df815901ce06445bf8772832306444c08b6f02821ed20c8c96b060625320acc0e7003600440ac8191050609bc16682cf02c10a0e073801b02b200440c88bad051a02a43f2806312d60a0c3da857505661fac15ec2f107610a0e16682c90fda141c3c74191815205643f2813b0e2a055c073806312da0c4418a81910fda15bc137896b0b7e16ec2838505133e1e3c14187eb0c2e1f8c20d87df056605343b984c9134e0af43f384d10fb90af6255847b09de123c1ca86cd134219341b0839f15d10ace3f2813b0632006c00883150f6a057c59e84d30d221f9c36884c308f6123a141c19104de05640ab834f0686006c0088283084615f453a8a1f02bd0a0e054815902ae039c20d87df05061ba444e88e90f690a0e00d8011075609de53a815e84df02a40ac896d10be09bc53a82d484df006c00886e916e106460ac815701ce02a420f84210fc61f7c3f480a9003600440c883d90fd6283c5e14191815206440ebc3d90fd5064627287dc82b3055c07380a900c625b418c81590322107c2c085ed0fc612842d487ef0c221fa426c87ea832302a4031896d0e0a1fb44b585bf0632269c250857b0b221faa0acc15701ce02a4031896d069e0d0c18c8159059e075c16f870510d2154c21183950fb9056607380a906a206440ac82b714c905663f6896d06a2006c0088159097e1fac30587ef04de12420c8c351057a29920abc0e703220d44054815704ee1fb20abc0a900c625b40ab828301be1f945848554850725b4031815705661704054830d04da1f941d58773028204fc14143ab89d61f72186c96d00c6055c15985c10b7202a442f886b015225b403185b912d6225418187050fc90c0e283814105071e3c16487b482af25b403185c10b7202a400d801102ae217c141886b0e0a2eb2141c96d00c602a44b585bd050626f42eb84ad0fcd055e4b680630b820c6416f82f102ae25b403182df0b82006c0088b7f17590bc600d801109b2139c5d642e3859214e216fc0a90fd10b564b6801b00221c143ee84eb02bd06460c882c792da018c58542c5855a1e02159c98d0b7a261a156ca170ff50a0e18a89b10b7a26b213cc317062a16620c8c3510322039c13bc06308fe0b3c00d86808323064413b427592da211c309884b06a2006c13a427792da211c309884b06a2006c119827584de0692138c589094d09be1a8801b17fa16cc0d4423392da236441380a910be088e03181a1844206820c8c0e704460644137823305922dba119c26f04661f1c031826d10661e140a0898704e215fc1d6880e84e30c5c138857d075d09c639b80b7101d09b618c826c84df018c18c826f0af6126c250426f8036004453a815f0467285c3ff41918446006c0088191046605840ae86e909ce2102119c01b002212fc53a81588323039c031831904660644136c57b094d08ce1a8801b0a722dba0c8c22310661e7c054896d06a2006c3e38575053a06440a1869113021b441688841034a0a0c3a68889107611ec24787ff098a285c1dc422381ce018c1a8801b08fe15e42f585ad059e06a2073c0a900c625b43a1822304661d4c073861b0c2a1d543ab85790b5217aa073c0e70e7e08cc53a875281cf1d2c119875304460c5c116826d0e3609bc3aa8579076e039a137c22d04661d4c11180a90e86018c4b68319062e16e430785c10eae0b4c450857d01cd09b611987530446018c4b6801b0022227413f82770eaa15ec3a8896b09ce16f40af831b130d08ce11180a90e8625b430e874b0ea20e6c23c422381521d0c4b6834f06320c5c00c822304661d4c30e86130e961d5c31185a901e2176432a89cf0b0a1d0439f828f12b908ce05487430446018c4b68319062e08cc3a586150eae090e2ec8206846702a43a1822304fe1c6c20c8747069e0d0c18b8315179609241e383d10e91088e4b6834f06860c5c3aa84290c321d4c10fc57d0769072e2c183b481530d4400d81cb034a084405441cb843a02a20dac01b0022160434640e7816e1d1a054c0a90616039c11982bf055e06d4186826f0ea21ccc05987c2836b0d4400d85da81cf0c2c008801b01520d441a186c506a2006c0d482b10502072a054c3510686006c00880a904520c2c36280a90452074418540a9843e25b41a78019036a0c2c0548233055e0b1407a844b0eaa1d4c30580e70ead02a61218bf904da1d3403180a9043e06d4185896d003600441118b590f3a09c43cf86170c161e543d08bfd0a9e0e5445784ee84e30c6418b82788487018c054821f036a0c2c18c8317002a0d24121808904e2088c3ce82750f3e09e616385d917e6) (ReplayFast.packedGroup 6 0x18c3a380b70e3502e605c880a81c7054406f40b38ea602cc39a40a986320c543fc84d30ee9018e1c787b901661caa030c06101f2038c0ac80e700c60684054819d01d102a64b6806301520184073860f039502a603080e301ce02a43da80b301721c9c2bf87de80c7039c0ac80e300c203e4054806312da0d441a78343003600442bc81b501e210940ab857f095219542d6817d141608cc0af81ab03220824121828683231c9c1ea87e082fb0acc3f440f1836a0c6418b85d9036a1064071827f0af2039c03080f90152018c4b6834f003217b42d680f501fa276c07c8019069e03d442680f10612023451040fd81f6248407e891682af06d407380e300c203e41a78343084a1ef42bf80b30e5d03c607c8019069e03c4426815702fa1ecc059872482b30564071857903bd0566071806101f2018c1a7834302b215fc214819100c2039c0e5c0e302b215fc3e380b9101d05660ac806101f2038c0d082c6832306444b541a1869e0d0c18b821f085106464b685bd12c9056603080e70e6e02cc3e340e794ea038e054896d01ce06443f587ed0c161fbc176806101f202a40c8896d01ce1fb43f586170fc6182c3f781cb00c625ac2de85bf01c613743ad40e38f9603e41a78343062e038c4a1894702b20b4a0c8c06312da02a4073885f00c203e41a18011119a06440d08076832325b4073819105da081c073806101f202a416981d6840f018407c896d01ce23340c881cb02d1075e03080f912da039c4668191039629140eb86190fae05f43b341d78fb205f43b441cb869e006407a820f01e1064632e86190c26212a0b4c0f9069e0d0c18b893d02b30c7c21440e780c203e4031896d069e006407381910b0a056407a81df0396184c162884503ae24f40b484190e720f7440841d781f20d0c00880770596088418441cb8b0a077c03080f90152018c4b6834300221fbc30887e3039601dc165847f145e106439383dd0fbd072e00c806101f20d3c031815901ea112a0c8c0a903221ed40e5819d0fbe0f741e7872716d21f820e5c96d015201840e587ef0c221f8c20c8600839716a432a85830c0106464b683170c26072c0c881b580c611fc03080f9068600440da806308fe018407c834f00322c4a0dacb571279064603080f9069e0d0c212826f01f20d3c00c80e90c4603c44e7815702fa1ecc05c87ce82fb0a4c30141578eb202e43af40e9902202e43e440e780c202a44b687eb02ae03a420c880d01ce25b403080a90fd6055c20c880d02d202d439a41698b0a0c6418b85d9145d05662c285ad057217b2074c3170a02018c23f806106a2006c0ac85ad01d20b2c0d44159901a018c03085eb0b0a039a0abc2c50b5219542c1858501d32034073c0b90f890186054896d06320c5c073815702b2064410381d700c203a420f82c50b52176432a81b503120c22074c01b0022217c39d824102bd01860eb8207032204ec0ac80a900c625b41a88319043612842ac858110be233403087c5108e197412a82250bae2ff4348889301d219f40b48491115905a60b4831503f611a40be88c500a20e5419b406180c625b410380a904360c64250858110be0564466861900c209d210dc1d7040e06440ac815701ce02a44b683190036004418a815f02c2284c13586190436224c41984c312d1086e30e8319062a284c20f82cf0446208c410821b09860b344d3426b83ae064400d801102c2057c103815902ae039c4b6826b083e0b3c41282df05a909ae18c8315032200440eb801b02be284c1038839106211ec3e2857502c204ec0ac80a900c625b442f88cd108e086c11285530d220e5436883fd091d075e10381d6847b0c6459d42078322018c00d801104da081c13b8233863215ec26c84a0840f08cc0ac815701ce018c4b6823d083e081c159423d84da0644054806312da0c6400d801104d608f40af426b846609aa136cb7f055908ce119896d01ce0a0c0c880a900c60c6400d8011175a08f62bd8291094108ce0c880e7057a0ab20c8c191047a06440ebc15902ae039c031896d0466075c20f858513fe0b12119c35100360b8a0ebc96d00c602a442f8159119a0d4400d81a1061208540d2419182b202a4031896d0322075c136885f119a25ac11988470a0e06843ce423383ae0644241826d01ce055c4b68159119a106c2c680a910be0c6418b86190c261f1c42588a10fb20a3c17b823305a10bde4c0814102861e1416f879e84db075c0ac815701ce25b420f826d05e3208c16ac61d107d09b64b6815903ae039c0ab841f0842064418c83170bb20b5430e87c5129a05040a1826d0f3a0b7e10d830885ab201441283dd079e1cbc5b48812859b0bdc4cc42c5858a20ac3098824858b187430a884884db1dec30e878283af05640ab80e700c625b40eb841f0af209b41418207058a287c3bd86150f0d0b163bb87808567211430a88228507055c137c319062e1762136c1d701ce055c20f819102b2018c4b682438af20c6418b85d90caa081c2d687b10282260414787d10c2a1f6a0ebc19104861f1c3ff81d7142e1e120ebc1570282075c4c584e51081075e1a7834309822e4442081d70845090e0c8815912da186c121826f050609b43de428380c625ac0c8850703ae06843c8426f8f8609b60a0894c84870b140ac896d0c362dfc3bd81d70ee906460ac815701ce)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac06542738ace0b0a060c31512c225a4060834112ce09cc5da4341818204743fd80610a8e258c29d896b062a2584188834108b211c41c689650d6e01a44ea893b15a604844964341818204743fd8061062a25841a7831706920d0435b89d515a624b409183c708a21fd431386f286830c544b087fb00c20dac2a3838712c503063fd80610a7625ac27a831512c20dac2a389630a92255c1a780150692114c496808903ce10bc36c8341018211542fa8ae10a6d030618a896106d61fec0308609069e0d2422c863b0c5618fc238838d08ae1a744b286b707761f745d786ad06261d743fe872904be2bfc25880c10d450d0618887fb00c2151c2a4895712c614ec4b584f508a624b438b831512c20dac21783410692005404481e7085a10dc5b5838c885f0d2400a87fb00c215244ab854712c614ec4b584f508a624b404481e7062a25841b5834f0d721b841c48459085d10de4b38317062a10dc21c8696885f259c1a480150ff601842a489570a8e258c29d896b09ea114c496808903ce0c544b0836b062210bc38c838d0ec61ae435e83410d9610e453f442f92ce1fec030854708c2258a216c967069e006421683ed085e1dac49d860701ed114e18a896106d60d3c188834900ce00fc0f589df0cd219944ea85f506821adc1c48459085a11544b3444388861fa214bcbe9052d0ede16f87ac84af018418b8583076e174432a40f181e220fa12ac25504ae1dca226c05f09d60ce2223c5fd0ca9110e0fd87ac886b20bc3cb8836880f0e6420342c384be164c3848b1c855b1e041568836843b0d3c1a184270339085e008821d058601d410b887888670c5c18a844d078510ae1618be887ab0e5c1ea442980ba0ce2158c34300220ac2212c319062a09fc50981f8871f0c5c18a838f0a66081c41283cd166e206a210c31908f9107e3f482930fa910663f382930fa5102e2d683aa85ab0b5426484c510710ece2c083b2880f13a445d43b386320eca1fec7eb03fa1e0a1f5c31506660cd402f84ec875715e432a4297852e1f2c1d587b287b70c645dd43d98f6a1dbc0fd87a2859f0044167807510f10f5618a82a580ba0cd214ec87f105d0a0e1a783490bfa1142116c2830fda08b43da428385061f1c14e879e85070a94141423d81be08f45cc410f821e2faa158c2af05610f4e31f827685e30bc4323896c879f212441a87c917aa1e1a107c3cf1056083c3b543cf879e1d8c2188760879f10d421d881287631ea43d783df0e410ac6158807685fb0d3c1a480cf08a10aa618c8317076108b611682a90505083610681a4844f0d3c113429f8f720f74391425d8ace097c5578592832f159c12f81970b25089e2c38c12838716040ef41a18fba1fd40d087fd0c3a25b4322880105ba1fd43fe861d12da097c18c831705fe1a9c33d83d90fe2160c12e82eb0ba6263c11082270a9212840e1425d853e0f3a0d0c7dd07a2200430a82dd04ba25b414686310ffe068415282a10e221e443db89f705fa1dd412d82fe87a3189c03040cb81961fd21dcc7dd0fea20041dc80cb8ffa1a943fa831507b21fc406586ee853f0a3400d8011002a006417b858b0e8a0a7c3db43cf8d4a1fd21dcc61512da18c43ff825d051a0a9415082950f221edc3e682fd0eea07ec0cf87a684bb18544b686310ffe068438889f70e1a1b3c2d185710fe22c0c12d825d0eea1ca4273889a83432c740d0842b08621d7413987f283871ff43ba87f70992006c008815d0f2204fc0e1898b0f4e1d3427743af875e14c41e787a6875f0184304856706320c5c38686cf07721fc42c383af10d2100c28185c4879f0c5c18a8b1d08560f0c0be87f308761d721e5c3170b0e30721dcc3cf07ba156a1d9c517161905b618c831502d90ec62c2856287570a743c6439f833e1f521cac2dd05ae1f6a178c2f10fd10e3e103853316d20f6442d434d862e138217bc58305ed0c362c181de85ef0c5c21083b685c71f140a0883085bf2114298883685ab20c4263882c85a30c6418a84d109710b3641083d3102d0b2e18a853b0a820cca120c19f04821dc2163c8bd13310b163c184c30ef90af60aa827085670d441a1852515a214aa156c16708210a161a8834306320c5c1a482850ac50a4642087c305421fa213dc0610c120c6418a87c3107e04b42608a1304f509c618c8270850f0c6418b8be284fb0b5c13e42838f1e0a843c5427f907e09ee41b84c3105d05b60b684d70979081e299820707ba0f6c41242078e5e081c39a426b84f61cb4135872a84f709ec13583d5100909ee40983db100509de31e862d04eb033c136c27504da204c1ef881a84eb1cbc39a83d30e59033e1a7831706920c541e183c7019e1152139c317062a033c1e5426f80a20ce2136c3d707aa2092135c3d1079a1cba121c3fd0ff109062d282d7052a09ea119c847076620ca112c0c30f35088e4208351068614ac3cd80df047a04ec3e182a90259086e18c85650ade159c2538830841f10cc40e420986a60d320a8c1c102a1081e1ec84f083af13f41394109862e04220e5c1db16d906d6114895e83431834536419186ae29aa0bec20d14f105660e98b7482af00944ee4151804a2efa026c2490099050e0138b8e827b0dbc1f540f187ae1cca074c397014d039e09e877d0ede050c3b640b5823e24ea031c0630e461cfc05a87b880c7) (ReplayFast.packedGroup 6 0x20bc3cd847b0ad201a43c080e7170a1bdc368848f02760a74160858503be0bc2034c56900c2182418087c304b22b3437b86f90da227dc247813b13921d4403483b7061a02e2034c0a900be018430480db033e05f420f87e915fe1d92020c04100c20c6418b85d2808303d405484ab0422010409d80c3080e0a3406080610c1204fc0f3853100d21e743c7879f0f12065a034c1e702ae050c0e88af50d6e02a4203828d00c218241a8834f06860c4400d81ab05020ad415d8917079e01a43158427124d055e0f380a9080e0e6414680610c120d441a78343003607440d58281124a0ad415d8945079e0c6c081862b084e26ca09fc0a909560844020813b01860e6407a80c1062a04fc15280610c56055c3ce879507be1c7a0abc0610c5602a42038157033e0ec20abc28d00c218241a8801b02c20b240d581570efa1e0c3c2876f0ee60904244830f04161a7a0abc28d0a060b8c0ab87ed06061f920b0c16b02c21e0c3bd83df0e3905ae3f5872707be1f8a0b0c50300c2182412d81571062209442387530fae122420482d70d5228e20abc25b0276018430481570df227dc17d82d71201055e03086090466086c2c9413f81ea02a42558211008204ec0618407051a030403086090c8a04fc3d08787079e1fbc424883504b60ad41ca8b8517021be209fc0f509560844020813b018604fc054839912c504fe22c828d01822bd40a186b90db2143409f81d1123104fe2d180610c121e743c78713085a09ca07ac0a909560844020813b0186101c1cc80c100c20d4400d82290c5a03d40ab8993028604fc48f415785ea0d4400d853104021a143448a730d7a2bdc57a8925027f074415881a881eb0a3403086090f420afc1e740c3818625a2073c1610151030e11280a900c2030c157817e8187089406184ed043202a402f83510036039c06d81aa81cf02a4030864905a60e5c03a80a6818702a403082bf02fd01061468211095602a41a8801b00820894061898b09da086402f827b04ce0ad40ca816b0355030e0208225051a084406084ab018613b40a6827a818708940ee80a9062a26bc49480c302e6017c2ab8914818707741a7801b002200640af8bad056a03d40b487508083084405480610036004420380410a9208840ae898a808302a42038399051a0844060835100360c5402080c3130626144bf8361070e1ae425786d9158a14340d281ab0ade0abc15a848f07b21b4c12a864a818702a42038011147d01b63c381fb0fdd01060548407042203041a7801b002200640f3804102ba057c5d681dd046a0ad407a84f501860d940368af4818702a41cc806106a20d3c1888925128a19540ab85b70bfa26d2036c351069e1af43658a7f0bea16dc32a404181520e640308609062a260c4c2897f06c20e1c25784b10d721af435b86d90d121b2c3568ac50a1a08045b28a7f0ade168c16e848f0d9a1c2c34a85fb00820efc03640c181520d441a1801b002206b40608165027e25ac061840702ba06940d4821503e601dc0de82b701ce25320dec13912fe06360db8980827306f409c417f8c9205861cb83ea827f030410881ad02ca12ac03083510632006c008831702fe04fc276818d0ba626a40e181611319070e0d68351003606bc106899a831b06340e181ad06a2006c106822c838706b41a8801b002205860b08a81055106360d6801b002206dc0d981fd02c206342c281c3047507f60308319062e174c4c0413f818206b40b2821102fe02a4030801b0022101c4b586210c7215240ae8223045a0ff40fe813f0fc908b60308319062e25fc2e981bd131d04fe03086090ad204fc5c2847b166a123a111c0c104220184304877d0f061e1c3b9856908f6097c16e85930dee1be436889f7091e06f40d982f8842312ac054827f05aa101c162417f835a02a4030831900360c5c18a89c30ba6269c0db81c1037a2664494898b14f6026c19b416580c20d441a182eb0a5903060d680a900c20d441a180c102ca030403083170b9e2bac03085cf01520ecc0d683171422179a0b2c2cb0a5503061118173035a05945cc817f06d603020e1c1ad06a2006c5e0417f835a090c41f40c1835a088c0b98165173204ec12180c102ce0184304826102fe19fc37c85930ad6159c42081c31016162c1a6827482ff06b40b9823d048605fc28f81f70cf21eb43f482e514b105960d682430182088c0b380610c120d4418c801b07b6129c1388565107e227c37b867d02ca08b40d28211058606bc0db898c858710440de899a82cb0184304883f02ca1f0a111c1ad0586088c121c0a9080e136c11e422385860ebc12181ad01520184304878109c6088c41f43af81520ecc3308420858706b4030835106860b0c175852a858702a41658060848706b4054806101820b2c0d0c351068614ac065c2eb00c1030626081ad01520d441a78343047a017c09840a98ff6018416180a90c7a0682054c7fb06320c541dc84d30182130412180a90a2e1082054c3b90ff605cc06084c106320c5426982430ffa0b0c40080a900c21ffc2d180cb0c7e0ebc3ee415380c216240a98c1087730ee406084c1062a1dd43fe88c509921fe45a587f687731fec030863d07a2068631d83b9034110b62b380610c12097c2c986f10d9e0c4412e85c907ca1aba1b5c043050d0d0627a86b50a150b0e3fd80610c4e)) (q (ReplayFast.packedGroup 6 0x104030862d0a4a018c02f8319062a12e400a8061009e18b441b405f8082140c00a80a900c2182418c83170982126426688a1107220ec3e087d30b4a0a6455f404f8082140c03083510686017c260853b0a5614943208063009e02e2031c26506a20d0c29582bf0565017e05980a900c20e641cb8640808302a402082d1008202a41cc8015062a017c3cc822100c626444c9836103de0e1c48786b70d5a0db418e89310002022c56d891e80c70054031883b008202a41cc8061069e0d0c18a80690c7e2084036874f084e10244d689b303de244c02e827680db018431f805f0f3202a403a81b504ed01a600a883900c620ec2b3804100be1e6411080a9080e1dfc1cc80610c121f9c0fd87ab033e1f4c2a6829505ae130406c889e80c7010400a805f0f32088441c80a9080e1dfc13080610c120ecc31086390c6e20b441e8821170a1be44fb80630e9e0b3c293890280c71f9c16e80610c122c0417f841903f6067c3d5405f8152101c4b5806106a20c6400d8011062e06b4121815d105a141c0d2883b042a174c0de4041802a02a4020816d106d010602f80150152010426688368083017c0208319062a13b44e5821280bf0c6418a84b9002a20da020c0a90632018c1cb8069066201740208869040d01060318069013a02a402e80990662017c1cb8319002207e402080b7071e09b4592887904ae2c3c0614069862a01b4054806900c60e5c03084cd016e0e3c12b86410c920b9c10b821c80d302a40318397002a20e44108317062a0b341ef8b370e61018e0548315066a258c0d6831500c601d4034892306c22ccc4b1806300ea0c540d680a900d2248c1b0805d002a0302034c0f916b601c2031c0db015201740308343062e0c540318069076a06742c18ad707861ccc1eb881881b7258c0548315066a017400a80b708b2037c1b080da81bf0c544b040db870a1adc35680c181e20c4a05bc317063e0e3a020c4251385005606f80b70082030405480610c120d441a18319062a036c00a879d0f3e05942958bed02a6159c26d85890eda0cdc252816704c2227c028813b13f9005606d80a900c200541cc85430a760b1c4db80e1039e262a070c01115ea1ae45398ab3125201d455a401580820d0c1a880b70a4a055411f804106860d4405b8525050e16842c480db00220a3415f82c917d60a140b480b7002a018430487530e8609743aa40b780c20bac06f406d867202a2020c04101f203040548061062a037c06d80e10732101c29d806d066e01d402e82eb0f1605945cc871f182202dc15140e181be036c020801500c20d441a78343062e038c292852b009e19242158b9d0845013e1e580a907aa013c14f87c4809f01d4030860901ce2034407856d159a1bc4367804f17d210ac08b828d05761f7c070827d0f9d013e03086090806013c2e685c5054216842d187df0c5e2042073c0a907aa018418b83150aee02dc39b80e7009e0f0c1d040e781520f5403a80610c122fa42158117051a0aec39380e104fa1c92071c04105ee037c03085e10bbe0304054811b00ea1e2c3c980b711661c7a06fc01512d5010600a804112d6036e10880c1095602a406d84070a32220a06dc211098202a40d0858f0432017c5384041808200544b580b980c20c5c29d80b900c60ed41a883430b06161c29240b9916602a2020c0a9062a10a400a89c300c20bac0548351068602cc1cc80410a4902ce18a8333015101a605987c4802b02a418a801500d20e6445a406d862a26dc4d78a27125101a600a8503018202a418c879b057a1f0c03484a70b0e202c05b88b30e6501a62558503002a20fc060879b057a01a42c7878102ce01b43e180610c122b3437b867d04b2120c09d849d025a0ab40c081f700a202e42dc850f0dba1a2c06d87e908860a3c1cf40db8956018417a862505be080205cc7c30152018418c831710820a6415587d50ea2228403a80e90c8101b63e180610c122b3437b867d0f02096418c842101be21a409d880b025a0ab40c080b7051a0a440fb8051139a1cca034c0a909c6038a020c0a9072e089c103401580d2084405480610c120054112883f105e15a423d8041091e1b243788b85159a164c3c087c304a6098c02f8219029a06546068732808301a400a8841044a0104108850309560d3c1a1813b00da07dc0f28075017213b44d380e70b86109c4de40b9802a01a411280410a0604ec03681f703ca01d43a88841018212ac0548061069e0d0c0b9805f01ce1924411842705ea10244d189130d0e0812036c069002a210411280410422140c25580a900da036c276898f02e627243a882a70fd2239c02f824b060d01b611280611332039c60c401581520e6418a833501ea255c054805d00c20e6403480c1062a298c27a813f002a01b40b085370bea19140ab80b882c31b2c35e8af512c5055e2e1831501520e640ab896315ea1adc4ea892d0dea25820abc31501520e64531805d0116055c3f5878f0e4e23cc3d283dd1366067c3ef841b0535055e153896308922462036c04112b90056054840700d2018429881eb00da18ac0f38061002a0d24322826d08660224496413f87a6018207ac0a90732084418a80db04420b6c19b40db818212ac03085490f36086427640698b7203040548069073202e65e2896280d301041088503018212ac0308609107e) (ReplayFast.packedGroup 6 0x17e02f890a80cf047c1f6846106ce019c59386af00f61ada02fc05f011a3014496405f80be033c48c89650196004c1be838106762d4456e8365070e1ae45398a1d003e2ca44b581c112ba1b8c22540cb8026259407b837d0a7e032a07bc91901fa25ac0f88967164e2d7c0a180f7035a07044a6896d12ba06245e440fd83e20c1409281230242053c07e81c717920d9400f896d08da112c45c40fd92d60d944ae80fd02cd05962ef854302c905ae5348b3b14a505a656388550cb5017e02f895682cf0704224416589fa2f3a0a6cbf10d761b0432986b90db21adc233833d075a034c3758a5f07c22f9c26484050a11017e485814d011a017a0a6c40317e62a2c19e8908815f074c27e80ae81bf0d7c0e984fd01be02da09fc467029903ce1bd804080df1194079403b837201bc32f803b0cad03ce09f838880ff0fd4079811d050201fc0f3823682c306e4603415f9816225a01dc6890d96275401d4049831e012209cc1390dda10e4567415b82ee121c601415782f62a840394155878a006a07dc0f301f500f601e83870d7a1adc34486cb182900ee0dc84f503d60dcc0b8823113be1bb437a8acf16ca14d40b384b300760b8436a4039807227820a4c14912cd021608883f5146a28dc05284a3010a01720a4c9630c1205220a9cacb0bfe16c4014413f8d7a1adc36586b3027d05262fc847708ca18240a440f786fa012c2fc836308ca1adc07b843f0d66079c255870308820ca20a6c103117103de1be804b08ca0dbc2fc86bd0d6e10fc36586b309562a0c194833f01ed05260a488fd05ea282429786d6829719ac4f4840c829323f45d988c681eb009c07a40cb8392032a074c0e903ad04be0a5812e8237046c0a4861d0c2a24120a4c11b11a21844467414189fa073c29540e183ee038203ac35300e901361bd804c827f0dbc193413b86b629ba09cc0670d3504c647188c10c26016a097c8ab10a102ce059812f026225ca05ac967016a24b2059c0b312e904c622f8970825f11742328976825b033400d412990fa21d40fd8876824f1b1c46588ff0c1e232208dc8fd11f2184c46341178bca158a082c009151103fe06988be81ef0eec21e40f583621bfa078c02b021d03b63448a9481d30ffc5e640e796fa22c4200855d0949036e27d80da81c70e8c1e140cb81962952001c22f020e000a034c4fd00d1011e0998853141a0ba4076801b008e07d2070c1390319037e60f852c81b70fe401440d986fe2f62067c3810141032e46e803e818b13f40e985e881870e0405240c187de0dfc01440bf96a62a2205ec381014d02e622a8b7b08a102de1af84fd13c502be2f0853b0a55004e0098960815b1bf457a401180220d2a040c0110a4101b6008839280c7004420e405d802204a2022c0110189010e0088ac280830044564403f80222792014c01106a9007600881488037004400e401380c6010400980810052006c4858011012224b401f836115e225a45a4894d005a04cc1e0804302b6068c24e84950ac60094022801d015e02b41d2893b0896049c128806d117207b422c8a31168d00a61b0895d03820172009c96b0082242c00d80290102024449681db0b8e25a40c9853f0026199435c89d703ce13f41158ba312da07644b240138a7e29cc05b894d00262c544b240b794e6009c03284fd17462dca059c45d12f1006e0408063003502ae00b87008037255c1b080250035020603189188053018c0208029121625ac4ae8081012224b42e38b3f12d102061b089571232005c02ec18b089100a6031804100522464485894d12ba062c0488b2d172624b2014c063005201744ab406d92ce02ac3508a9a80c7018c04b806c80c7255c4b0808100c502a61c386b90d8603fa040c6ab0d6e275437a406380c624b203ac9d3035101b6020890a80d314ec54c40638082022c4854061802200bc4298a0d0266127c0438081025200742da83a715d5017e35f892c80bb0d8400d404180822582027c01f1231006e00d8918808300e443086aa8037005c594401989fa06aa001c0bf000602f200ac1a50be62ab2008c061002a004431d835101520c541cb83330686006426f852512d6018400a80110c760d4431480a9062a0e5c19984d50b2a137c00c834f044a19542db819f076d004600d80150152018402084e50b2a013c008881910460c5c1e6831f1015013e0308317062a0f0c22380ce8083006c00a80a906320c5c18a8333073201041e38249097216744b4857b0869010600a8041062e087c135401b802a02a418a844c8023005405480610036004418a84df0b2a057c32a8283009e260c4c483bd1031013e03080150b2a02a426f831700ba0ed4027405d8f7620540a08778809f21fc40f83cd100d006600a80a9009e135403086330c3e033c17e840b0c6218d41a78319062e00641d585d304ae174413583b7025e083c07b89bb1292269408287510c9e0a5a027c061002a18cc30f80cf0082095c135404181520d441a7834300ba04c200ac0a906a20d0c18a804100be0054027839700c61494266833280c70054020806300c1013e00a805f009e0104030864900c714ec2eb401580be013c02080a900c200541658648802b010405480610596005405483d50e6220e4027805f00c2190c13c83d7102d017e0658040809f018402782eb0081013e027834306a2))) (q (q (ReplayFast.packedGroup 6 0xd41b9895703d61c1c0bb80170002258456c801312d60dd4006803f07ea02d202bc09d0025014e333897e809b008c019817500a5012e0a9886c80930dd419684b5001313f401f88dd153900060bb81b30012000403e400982ee07ac0d98008808f11bc22740458a8a04d201ac919006a24b40098099007b255c333890a806b246404d8012800b0014495402f800a2712015c00512190086002894e8037032402d86150261002603e81ff0012012c3424013800a258a007c005132500361f78377007d002e4dc8005800a00341b280aa800b0014005803d125900364ab8005012224b4005c00b002600344ab801701590036009800f15162592005c00d1522002a007c00d00160e04007801b12da052410a8852802701e41c08013005e028c00283670016003455b802d00f202a4023893a802701e41c0802f0146002c00681e1156e0014009895712ca07ac461811112ba24ec4788034801b004c006800b129a00ac010895701ea1774230803596f2259a010c02112ca002c29f83670392009c233813f0dfe22e449d81bb01f203a44ae402b801a25341b3838112d227bc4ab802112ca00ac4b6846b162d00ae006894d001625a44f78957004225941b381c909fa009c233813f177a22e449d81bb01f225741a381ca8043002c1b384fd004e004c1ad816516f225b44b3846507121bfc35b81bb13aa1acc4ae8021163624ea00dc08d00150036017801b123201140028013006a0cbc0158367001625944b3895703d60e2c006893b12da043c29d805703aa229a022c919003600bc4b383810016255c0f580050056075455a808501f2218c49d4035808a002c002896512ce255c01a81eb01e20e2c49d4045800a00ac0058bf7006b25344b4896712ae11840bb81eb00ae02ca00dc00f00260dec0028367001624644b2802b05122ad402e86b901f20f8c3618a60801f004c5bc800a801b01bc002400b92d6002c00681b9004a2d72006c005001a02444ab400d925a002c0b08957000a0034009801b005a01240c381c5001d006e00d8005001a061c016800b15ea1ae436c8967038a0f040b58067090613fc49d8ac515fa2f7a00dc00d000a006c0098005001a061c016800b035a070401a8005001a061c016801312ba1b9c0b5856109fe2bf4058400d801a301c005400d801606fc4a6400b801a011448c800501160d944b3800b1259012e33a815a808b24640228956807b022c48c400d807a259400289190116119c496836716621ae4361804b12ba0034054893a80970eb40854045812e001201ec02f12320014045892d008a255c025811506ca257435a8bc70079012e08a81b712b90116002802b16aa0014022801306f6022c1978b4d0956255c49681eb177101160028045011603843378341125901164c7897f17ba266201ac24d049e01340b789f302b900be002809712310086089807e80370f042418bda801f04cc529804510e50016002890a80172c9c35e86b70d96275409c4005817a004c030800b00ee012c1c080050676006c59c400b80be002c57a86b713aa2a1c49a805f000a003c57a86b713aa2a1c0a6893880170e040078503000a017c0fb854d06762ce419284ab001600bc1918bb903ce1c0c22285dd11c1002e0fb819902bd001605e8005014e029402f800b00422d8408a805f001e24cc59381b70d762f6c329848300b228f2010c0a5014e002c061800f126a2c9c1f286b717ce2b92005c05f16c224da002c0a7014a0d9401080b700be05d4011800f036611845938bdb14922d9c05f86b90d6e121424482d903d20024002800b006a2f9c33a8145027a0fa40b140b780be125c49b40af820a051a00dc02f039a04cc00d40a78026029403b804b005e04cc0aa80a6814b02f402f81f70702029405b8013009601dc01781cd0266029c00dc0af003501de1b2805f070e1aec329807714bd02de05b8060818700cc57d805e8043008402f40b7802602dc4b2805f001e2fc435c86d9175e25740178013009604cc053800d025902de025805f001e25340d9817512ca2fc405b86bd01da036205bcbf10d6e017c00785dd017e24ec1f38be6801f004c007890a8167291c1c640af86ba0332053c04b06fa2ce419484d7099a28f2007c96b001e018602f81f7018500865b0892e801f02f40ea838100be07dc1be813700ba003c06788dd0189003e05e8061001e0e0402f81f70042029c030837d00ba003407380ca814f0e041b2805f00c2302c0fb80a703ce2d9c02bc95d035e2532010c35f03aa13f41c0805f03ee2eac07983fb01b605bc145400f92ca07541af837d00ba003c02f80df07020d941f181f7070e1ae435d8653016e003406580af0042281c0598057000a002c1c184db09960c9205bc38106ca017c1c386bd0d121ae436181f7014e079c1018309016e14ec4b640b786fa01741f1835f03aa13f405b852b0932124c2dc891b153e221420740df80be01de0ba894c801f0d7c0ea84fd0702017c0fb80f307f6036c145800f023201da05ec05f03ee02f206dc1e306be0dec06d80cb00ba04dc1fb8a11018b27cc5d5401183a60314008813713e5033e1be835b09fa0754553852d169e04ea065c4fd03a60df41af80df00ba02dc2968b4f182e16ac1d18116814f0df438180a703aa017407781a6811b0d6c0b2405f80be255a03dcb8d0cd5) (ReplayFast.packedGroup 6 0x24ec00084f50a1a16e4023896702a6118c2fc882917410006001801312d611bc1cd89670c12000427a85f910862e82003c013005a014c032800312d60014304801f06ae01641fa800f09e628ec2dc8047084e259c1cd805101a600fa002c065003e004c016835700b2000c029896b12da11d400283f5001e109c2798be4800b004c016805300ca292c32d866d0ca624ec003800512cd001e03280131496196c32986570d5a19c432f868912da01ac02c836907da258452d896900f6021452181ff040a034406a8031000e00dc16c8699023a03ac35380e505260bea004c93b01a62aea002c013005a112c032819107522e2a001c00306b6004c2a08005073600241f7802b006a285400640098026000c1cd800500121bec071800c8013000c00985410a7a002c2cf805906b6054c1cd8065000a09bc008800910b2031c06e40118b3e270442c80dd00ee006a005c003002601641ad854102a601940198919000a14f4137801f04920f2427e800f009a002402b896e80130e6c046804104d22242002c003002615041cc8071097614f402e800500b213f4021803b0022002403f807500ce147402a896c80130bb44518018800b0e6c001c1350006004c02c802d009224644ae806b002e0d6c27e8141173e003c4a684831276008401240038006177c04740038016177c02c803d00ce000c0028069011601bc58282f300d9001600585df007a01645bb84d50011000e005803d0bc6177c1ad802306a6001429180030b2e13545d84003800a148c2ef802307de270420b841507ea0fc4039835b00160124033803d005a178c034806f04de0fcc24084b70642000c00a804500c2007412480b0802b021c440807b10cd001601183ef06a6177c1ad800b00ce00f42f18529005201a400280148053137c2cb402386b600a428a805901022952005c5df0826010c01d800a800b019452a8513000a016c03140058bbe2c1452a8513023600cc2ef89ab160a01a401785e30bbe17540118005007621741fa828a805f177c4e0835b005e00a402f83f1082a221c0c2812e805f00bc0028107011101a6034801300fa13f402c835b00c600a446e852480d3004c02c806900130024249848080d301e40348059001101a62668069011f010c005c149001501e6266835b0abe13e403c8525153217fc009805900c6019c08d896c810f21bc02f8128806301ec0438a4303ce00c4036408d811a2234218888e811b10ec13488da81170e641cb811a80cb0124009404b8096004a028c05101ad01860288064808b01440304035806a0112044c15700d5021e4f6806a80570d5c015408594ee01aa041c07b14bd01fe1ab89f0808f0d5c023405d80ba2d4203ec05915f10126024890a80f705ec035403b86b213f4014400180760002014c029000101e60608000801b0034000401180220002011c023047101de01182ee80e7008c4ce4071864a0002037cba5000101b6044800080d7008c4ab406780460c2a032c02303350186011819880bf020c000405d86fa000202dc087000101661bc800080af008c4bd84f712b1015609380550c2e184430e88d680ab015430a861b120d0156469860d11a9014e0118957002e2462015c00106f211bc1f7802a809b0924095404380860002025c04b005a2462025c96500022dcc049890b003e019432d83ad01a602ea024c09300010116124824d049e01b405c404187320e6c472402986f200a2011c013012a0002006c379001a008a01ec359073a000201dc3790722054a01ac377002500ce009802d811e0002010c0210cb5009e0dc802680030004496402b8052082422883f90b5e00a2013c07113a22c7a012c1bb020201ca011c357084500860ba80230ca619dc057400f87ea00a2000c0210026026403c8001001e04cc01284fd039e28344298bfb157200ac0fa8247006a00b40c18b23004e00cc051403580f2003c04f403385722fb2012c00f004a2462015cbd103ea09345d34021807a003e007802b006601ac03c8021000100ce007802b003e00cc4b586590dd6034c4b2865101fe015453981c1023a019407d895c8057004c04e890a80432a441b98020804f13f40e78aaa801f01e401a400d8a361442001ca090bfe16c421140018002000c48c896508b6259a001c0130002003448c8003129a00ac013800f1215009e001894d00560cc41bb84730a7a0d644ab896d03d613f4020814b021200a44ae8a1103a60d12001c94d004e00ec4a68965013a25ac0df890b158e196c336890b01ae06741d680d30006213c0e3895c80570d641bb866309fa01040848a10801b004c0008919129a0114006802b12d225942a28359121605e408681030cc625740ac893a801b00344b44045802624644a6809d005725a44f789568043034c347400f892e255a006c24512d5000601a800f06ae011400080d300a601340b4899b001a13f44cb83710d6225044f8899080030004485400f808a0004010802b01a6013400740458002004c01a890b0066253403d895d008a05a44b5403f8bf2012a000c0350002015c009894d004a14f44ab804912c21bd43328a730cd604d44ae4025804a00ee4ab803b12d50006000809f12d200fc000894d006a0164485803313ce1944539866b008a257202cc001014100fe000894d006a25ac3378adf1215000602b894d12d2)) (q (ReplayFast.packedGroup 2 0x1ac525865b0cda197c365804f000203e400280710956001c4b48a5b12da13d401385b900120ea454b8a2912cd001e03280331232014c525865b0ca6020a002c0130066014c03289191496196c329832b010625a2000c013005a24640028609002600b41ab805900ca000c029896b1496197c32b86db000e) (q (ReplayFast.packedGroup 1 0x292c32d8653000a044c007895d09e6034c0428151007225a44b68a5b12c10016019805300ca2464002803912c10016009803300a6019448c800312d6) (ReplayFast.packedGroup 0 0x25800100260d5c02c8065000625ac019891900a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17816 : (runProg 6 (evenMask 217) (s17816,get4 s17816 0) p17816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u89 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u59 := (R (R (R (R Z6311 u16 16) u34 34) u80 80) u98 98)
  have u123 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u55 := (R (R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98) u119 119)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4588 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1225 u8 8) u56 56),Z2325,(R (R Z3259 u119 119) u123 123)⟩,⟨⟨(R u72 Z332 72),Z5165,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u85 Z1481 85),Z2537,Z3531⟩,⟨⟨Z679,Z5851,Z679,Z679⟩,(R Z1632 u16 16),(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨⟨Z1013,(R (R Z7512 u34 34) u98 98),Z1013,Z1013⟩,Z2011,(R u121 Z2977 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4656,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u72 Z1243 72),Z2374,Z3292⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5390,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,Z1513,(R Z2588 u98 98),Z3613⟩,⟨⟨Z765,(R (R Z6982 u34 34) u98 98),Z765,Z765⟩,Z1799,Z2796,Z4068⟩,⟨⟨(R u85 Z1072 85),(R (R Z7689 u34 34) u98 98),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u121 Z2093 121),Z3105,Z4368⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4716 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1363 27),Z2407,Z3311⟩,⟨⟨(R u27 Z518 27),(R Z5710 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1539,Z2647,Z3727⟩,⟨⟨Z898,(R (R Z7333 u34 34) u98 98),Z898,Z898⟩,(R (R u37 Z1888 37) u38 38),Z2899,Z4144⟩,⟨⟨Z1115,(R (R Z7762 u34 34) u98 98),Z1115,Z1115⟩,Z2214,Z3174,Z4452⟩⟩,⟨⟨⟨Z187,Z5021,Z187,Z187⟩,(R u27 Z1403 27),(R u44 Z2440 44),Z3380⟩,⟨⟨Z618,(R (R Z5770 u36 36) u56 56),Z618,Z618⟩,(R u27 Z1572 27),Z2688,Z3820⟩,⟨⟨Z934,(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),Z934,Z934⟩,(R u37 Z1959 37),(R u121 Z2942 121),Z4224⟩,⟨Z1140,(R u44 (R Z2249 u36 36) 44),Z3199,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4604,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1231,Z2345,Z3264⟩,⟨⟨(R Z352 u69 69),Z5215,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1493 85),Z2559,Z3550⟩,⟨⟨(R u10 Z689 10),(R (R Z6721 u34 34) u98 98),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1654,(R (R Z2774 u38 38) u56 56),Z3880⟩,⟨⟨Z1028,(R (R Z7526 u34 34) u98 98),Z1028,Z1028⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2981 121),Z4316⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4671,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u72 Z1247 72),Z2380,Z3296⟩,⟨⟨Z406,(R Z5472 u36 36),Z406,Z406⟩,Z1518,(R Z2593 u98 98),Z3619⟩,⟨⟨(R Z772 u80 80),(R (R Z6997 u34 34) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1817,Z2802,(R Z4084 u36 36)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7694 u34 34) u98 98),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2117,(R u121 Z3132 121),Z4396⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4728,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1381 91),Z2420,Z3316⟩,⟨⟨(R u91 Z546 91),Z5735,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1543,Z2662,Z3750⟩,⟨⟨Z910,(R (R Z7357 u34 34) u98 98),Z910,Z910⟩,(R u101 Z1894 101),Z2903,Z4160⟩,⟨(R u85 Z1125 85),(R (R Z2221 u108 108) u123 123),Z3181,Z4468⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5033,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1423 91),(R u44 Z2447 44),Z3388⟩,⟨⟨Z643,(R Z5782 u36 36),Z643,Z643⟩,(R u91 Z1590 91),Z2692,Z3833⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z7449 u16 16) u34 34) u80 80) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1969 37),(R u57 Z2948 57),Z4248⟩,⟨(R u55 Z1155 55),(R u37 Z2287 37),Z3204,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4620,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u72 Z1235 72),(R Z2355 u38 38),Z3270⟩,⟨⟨(R u72 Z385 72),(R Z5276 u36 36),(R u72 Z385 72),(R u72 Z385 72)⟩,Z1502,(R Z2567 u34 34),Z3568⟩,⟨⟨Z706,(R (R Z6829 u34 34) u98 98),Z706,Z706⟩,Z1659,Z2781,Z3886⟩,⟨⟨Z1033,(R (R Z7643 u34 34) u98 98),Z1033,Z1033⟩,(R u72 Z2052 72),(R u44 Z3069 44),(R Z4332 u36 36)⟩⟩,⟨⟨⟨Z88,Z4684,Z88,Z88⟩,(R Z1329 u25 25),Z2388,Z3301⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5487,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1529,(R u55 Z2613 55),Z3651⟩,⟨⟨(R u65 Z859 65),(R (R Z7108 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1863,(R u55 Z2824 55),Z4104⟩,⟨⟨Z1107,(R (R Z7738 u34 34) u98 98),Z1107,Z1107⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u121 Z3143 121),Z4416⟩⟩,⟨⟨⟨Z141,Z4959,Z141,Z141⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2429,Z3352⟩,⟨⟨(R u44 Z574 44),(R Z5749 u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1548,Z2679,Z3780⟩,⟨⟨Z922,(R (R Z7405 u16 16) u80 80),Z922,Z922⟩,(R u101 Z1899 101),(R Z2910 u119 119),(R Z4176 u56 56)⟩,⟨(R u85 Z1129 85),(R u44 Z2227 44),Z3187,Z4488⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5066,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1427 91),Z2464,Z3441⟩,⟨⟨(R Z666 u69 69),Z5789,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1597 91),Z2699,Z3859⟩,⟨⟨(R u91 Z980 91),(R (R Z7462 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1973 37),(R u57 Z2952 57),Z4268⟩,⟨(R u85 Z1177 85),(R u101 Z2307 101),Z3208,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4636 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u72 Z1239 72),Z2367,Z3277⟩,⟨⟨(R u72 Z392 72),(R Z5381 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,Z1507,Z2578,Z3575⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2792,Z3946⟩,⟨⟨Z1038,(R (R Z7648 u34 34) u98 98),Z1038,Z1038⟩,(R u72 Z2056 72),(R Z3100 u123 123),Z4352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4700,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1355 u89 89),Z2398,Z3305⟩,⟨⟨(R u10 Z478 10),Z5599,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1533,(R (R Z2641 u119 119) u123 123),Z3690⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7133 u34 34) u98 98),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1868 u98 98) u108 108),(R (R u55 Z2831 55) u56 56),Z4120⟩,⟨⟨Z1111,(R (R Z7747 u34 34) u98 98),Z1111,Z1111⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3158,Z4436⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5013 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u27 Z1398 27),Z2435,Z3373⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z5760 u36 36),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,(R u27 Z1558 27),Z2684,Z3811⟩,⟨⟨Z930,(R (R Z7429 u16 16) u80 80),Z930,Z930⟩,(R u101 Z1934 101),(R u121 Z2931 121),Z4204⟩,⟨Z1134,(R u44 Z2235 44),Z3194,Z4508⟩⟩,⟨⟨⟨Z300,Z5116,Z300,Z300⟩,Z1447,(R (R Z2487 u80 80) u108 108),Z3509⟩,⟨⟨Z671,(R Z5847 u56 56),Z671,Z671⟩,Z1628,(R u101 Z2732 101),Z3864⟩,⟨⟨Z1005,(R (R Z7478 u16 16) u80 80),Z1005,Z1005⟩,(R u101 Z1988 101),(R u121 Z2973 121),Z4284⟩,⟨Z1202,(R u101 Z2316 101),(R u55 Z3219 55),(R Z4572 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4592,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1226 u8 8) u56 56),Z2329,(R Z3260 u123 123)⟩,⟨⟨(R u72 Z334 72),Z5171,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u85 Z1482 85),Z2541,Z3545⟩,⟨⟨Z680,Z5852,Z680,Z680⟩,Z1643,Z2753,Z3875⟩,⟨⟨Z1018,(R (R Z7522 u34 34) u98 98),Z1018,Z1018⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u121 Z2978 121),Z4304⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4660 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u72 Z1244 72),Z2376,Z3293⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5394,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,Z1514,(R Z2590 u98 98),Z3614⟩,⟨⟨Z768,(R (R Z6992 u34 34) u98 98),Z768,Z768⟩,Z1813,Z2797,Z4072⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7691 u34 34) u98 98),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2102 121),(R u57 Z3106 57),Z4372⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4719 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2414,Z3312⟩,⟨⟨(R u27 Z531 27),(R Z5714 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1540,Z2649,Z3743⟩,⟨⟨Z901,(R (R Z7343 u34 34) u98 98),Z901,Z901⟩,(R u101 Z1890 101),Z2900,Z4148⟩,⟨⟨(R Z1117 u21 21),(R (R Z7763 u34 34) u98 98),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R (R Z2217 u108 108) u123 123),Z3178,(R Z4456 u56 56)⟩⟩,⟨⟨⟨Z191,Z5022,Z191,Z191⟩,(R u27 Z1404 27),(R u44 Z2441 44),Z3382⟩,⟨⟨Z621,(R Z5771 u36 36),Z621,Z621⟩,(R u91 Z1580 91),Z2689,Z3823⟩,⟨⟨Z935,(R (R (R (R Z7445 u16 16) u34 34) u80 80) u98 98),Z935,Z935⟩,(R u37 Z1960 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4228⟩,⟨Z1141,Z2276,Z3201,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4608 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1232,Z2348,Z3265⟩,⟨⟨(R u72 Z380 72),Z5221,(R u72 Z380 72),(R u72 Z380 72)⟩,(R Z1496 u89 89),(R Z2562 u34 34),Z3551⟩,⟨⟨(R u10 Z690 10),(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),(R u10 Z690 10),(R u10 Z690 10)⟩,(R Z1656 u80 80),(R (R Z2776 u38 38) u56 56),Z3881⟩,⟨⟨Z1029,(R (R Z7527 u34 34) u98 98),Z1029,Z1029⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 Z2982 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4672,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1249,Z2382,Z3298⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5474,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1519,Z2594,Z3620⟩,⟨⟨(R Z773 u80 80),Z7015,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1850,Z2803,Z4088⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7696 u34 34) u98 98),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u10 Z2124 10),(R u121 Z3137 121),Z4404⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4732,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1387 91),Z2424,Z3339⟩,⟨⟨(R u91 Z548 91),Z5736,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1544,Z2674,Z3756⟩,⟨⟨Z918,(R (R Z7399 u16 16) u80 80),Z918,Z918⟩,(R u101 Z1895 101),(R Z2907 u119 119),Z4164⟩,⟨(R u85 Z1126 85),(R Z2222 u123 123),Z3183,Z4472⟩⟩,⟨⟨⟨Z247,Z5039,Z247,Z247⟩,(R u91 Z1424 91),Z2449,Z3390⟩,⟨⟨Z644,(R (R Z5785 u36 36) u56 56),Z644,Z644⟩,(R u91 Z1591 91),Z2693,Z3835⟩,⟨⟨(R u91 Z967 91),(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u55 (R u37 Z1970 37) 55),(R u57 Z2949 57),Z4252⟩,⟨(R u55 Z1158 55),(R u37 Z2290 37),Z3205,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1236,Z2358,Z3271⟩,⟨⟨(R u72 Z386 72),(R Z5303 u56 56),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1503,Z2568,Z3570⟩,⟨⟨Z707,(R (R Z6842 u34 34) u98 98),Z707,Z707⟩,(R u37 (R u1 Z1672 1) 37),Z2784,Z3914⟩,⟨⟨Z1034,(R (R Z7644 u34 34) u98 98),Z1034,Z1034⟩,(R u72 Z2053 72),(R Z3074 u59 59),Z4336⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4688,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1344,Z2389,Z3302⟩,⟨⟨(R u10 Z471 10),Z5491,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1530,(R Z2618 u59 59),Z3661⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7118 u34 34) u98 98),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1865 u98 98) u108 108),(R (R u55 Z2827 55) u56 56),(R Z4108 u56 56)⟩,⟨⟨Z1108,(R (R Z7742 u34 34) u98 98),Z1108,Z1108⟩,(R (R Z2166 u74 74) u108 108),(R u121 Z3144 121),Z4424⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4963,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1394,Z2430,Z3353⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5750,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1549,Z2680,Z3783⟩,⟨⟨Z924,(R (R Z7406 u16 16) u80 80),Z924,Z924⟩,(R u101 Z1901 101),Z2911,Z4180⟩,⟨(R u85 Z1130 85),(R u44 Z2229 44),Z3188,Z4496⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5072,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1428 91),Z2469,Z3443⟩,⟨⟨(R Z668 u69 69),Z5793,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1598 91),Z2700,Z3860⟩,⟨⟨Z989,(R (R Z7463 u16 16) u80 80),Z989,Z989⟩,(R u55 (R u37 Z1974 37) 55),(R u57 Z2953 57),Z4272⟩,⟨(R u85 Z1186 85),(R u101 Z2310 101),Z3210,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4640,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1240,Z2368,Z3280⟩,⟨⟨(R u72 Z395 72),Z5382,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1510,Z2580,Z3577⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z6942 u16 16) u80 80),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R Z1786 u36 36),Z2793,Z4052⟩,⟨⟨Z1040,(R (R Z7649 u34 34) u98 98),Z1040,Z1040⟩,(R u72 Z2057 72),(R (R Z3101 u108 108) u123 123),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4704,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1356 u74 74) u89 89),Z2401,Z3307⟩,⟨⟨(R u10 Z481 10),(R Z5616 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,Z1534,(R (R Z2642 u119 119) u123 123),Z3691⟩,⟨⟨Z883,(R (R (R (R Z7297 u16 16) u34 34) u80 80) u98 98),Z883,Z883⟩,(R (R Z1870 u98 98) u108 108),Z2896,Z4128⟩,⟨⟨Z1112,(R (R Z7754 u34 34) u98 98),Z1112,Z1112⟩,Z2170,Z3160,Z4440⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5014 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u27 Z1399 27),(R u44 Z2436 44),Z3375⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5761 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u27 Z1559 27),Z2685,Z3816⟩,⟨⟨Z931,(R (R Z7430 u16 16) u80 80),Z931,Z931⟩,(R u101 Z1939 101),(R u121 Z2932 121),Z4212⟩,⟨Z1136,(R u44 Z2236 44),Z3195,Z4512⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5139,(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R Z1469 u21 21) u25 25),(R u57 Z2490 57),Z3510⟩,⟨⟨(R u10 Z676 10),(R Z5848 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,(R Z1629 u16 16),(R u101 Z2734 101),Z3866⟩,⟨⟨Z1008,(R (R Z7479 u16 16) u80 80),Z1008,Z1008⟩,(R u101 Z1995 101),(R u121 Z2974 121),Z4288⟩,⟨Z1206,(R u101 Z2317 101),(R Z3234 u59 59),(R (R Z4576 u36 36) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4596,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1227 u8 8) u56 56),Z2339,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u72 Z335 72),Z5177,(R u72 Z335 72),(R u72 Z335 72)⟩,Z1483,Z2548,Z3546⟩,⟨⟨Z681,(R Z5870 u56 56),Z681,Z681⟩,Z1647,Z2758,Z3877⟩,⟨⟨Z1022,(R (R Z7523 u34 34) u98 98),Z1022,Z1022⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2979 121),Z4308⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4664,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1245,Z2377,Z3294⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z5400,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,Z1515,(R Z2591 u98 98),Z3615⟩,⟨⟨Z770,(R (R Z6993 u34 34) u98 98),Z770,Z770⟩,Z1814,Z2800,Z4076⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7692 u34 34) u98 98),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u121 Z2106 121),(R u57 Z3112 57),Z4380⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4720 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1379 91),Z2415,Z3313⟩,⟨⟨(R u91 Z541 91),(R Z5716 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1541,Z2651,Z3746⟩,⟨⟨Z904,(R (R Z7354 u34 34) u98 98),Z904,Z904⟩,(R u101 Z1891 101),Z2901,(R Z4152 u36 36)⟩,⟨⟨(R u85 Z1122 85),Z7814,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R (R Z2219 u108 108) u123 123),Z3179,Z4460⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5026,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1421 91),Z2443,Z3384⟩,⟨⟨Z640,(R Z5773 u36 36),Z640,Z640⟩,(R u91 Z1584 91),Z2690,Z3824⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u55 (R u37 Z1961 37) 55),Z2946,(R Z4240 u56 56)⟩,⟨Z1147,(R u37 Z2278 37),Z3202,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4612,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u72 Z1233 72),(R Z2351 u38 38),Z3267⟩,⟨⟨(R u72 Z382 72),(R Z5269 u36 36),(R u72 Z382 72),(R u72 Z382 72)⟩,Z1500,(R Z2564 u34 34),Z3564⟩,⟨⟨Z691,(R (R Z6785 u16 16) u80 80),Z691,Z691⟩,(R Z1657 u80 80),(R (R Z2777 u38 38) u56 56),Z3882⟩,⟨⟨Z1030,(R (R Z7528 u34 34) u98 98),Z1030,Z1030⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z2998,Z4324⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1307,Z2385,Z3299⟩,⟨⟨(R u65 Z447 65),Z5478,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1527,(R u55 Z2600 55),Z3642⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1851,Z2804,Z4092⟩,⟨⟨Z1095,(R (R Z7735 u34 34) u98 98),Z1095,Z1095⟩,(R u44 (R u10 Z2130 10) 44),(R u121 Z3138 121),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4910,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1388 91),Z2427,Z3341⟩,⟨⟨(R u91 Z554 91),Z5737,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1545,Z2676,Z3775⟩,⟨⟨Z920,(R (R (R (R Z7401 u16 16) u34 34) u80 80) u98 98),Z920,Z920⟩,(R u101 Z1896 101),(R Z2908 u119 119),Z4168⟩,⟨(R u85 Z1127 85),(R u44 Z2224 44),Z3184,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5053 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1425 91),(R u44 Z2452 44),Z3415⟩,⟨⟨Z650,(R Z5787 u36 36),Z650,Z650⟩,(R u91 Z1592 91),Z2695,Z3854⟩,⟨⟨(R u91 Z971 91),(R (R (R (R Z7452 u16 16) u34 34) u80 80) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1971 37),(R u57 Z2950 57),Z4256⟩,⟨(R u85 Z1175 85),(R u37 Z2291 37),Z3206,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4628,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u72 Z1237 72),Z2361,Z3274⟩,⟨⟨(R u72 Z389 72),Z5341,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1504,Z2571,Z3572⟩,⟨⟨Z717,(R (R Z6844 u34 34) u98 98),Z717,Z717⟩,(R u101 (R u65 Z1698 65) 101),Z2788,Z3930⟩,⟨⟨Z1036,(R (R Z7646 u34 34) u98 98),Z1036,Z1036⟩,Z2054,Z3089,Z4344⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4692,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1351,Z2392,Z3303⟩,⟨⟨(R u10 Z472 10),Z5493,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1531,Z2623,Z3663⟩,⟨⟨(R u65 Z866 65),(R (R Z7131 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z1866 u98 98) u108 108),(R (R u55 Z2829 55) u56 56),Z4112⟩,⟨⟨Z1109,(R (R Z7743 u34 34) u98 98),Z1109,Z1109⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u121 Z3150 121),Z4428⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4980,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u27 Z1395 27),Z2432,Z3359⟩,⟨⟨(R u44 Z585 44),Z5751,(R u44 Z585 44),(R u44 Z585 44)⟩,Z1551,Z2681,Z3789⟩,⟨⟨Z927,(R (R Z7410 u16 16) u80 80),Z927,Z927⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z2916 57),Z4184⟩,⟨(R u85 Z1131 85),(R u44 Z2230 44),Z3192,(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5084 u56 56),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1429 91),Z2475,Z3489⟩,⟨⟨(R Z669 u69 69),Z5799,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1606,(R u55 (R u37 Z2703 37) 55),Z3861⟩,⟨⟨Z1001,(R (R Z7467 u16 16) u80 80),Z1001,Z1001⟩,(R u101 Z1985 101),(R u57 Z2955 57),(R Z4276 u36 36)⟩,⟨(R Z1199 u119 119),(R u101 Z2311 101),Z3211,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4648,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u72 Z1241 72),Z2369,Z3283⟩,⟨⟨(R u72 Z398 72),Z5383,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1511,Z2582,Z3589⟩,⟨⟨Z724,(R (R Z6949 u34 34) u98 98),Z724,Z724⟩,(R Z1787 u36 36),Z2794,Z4060⟩,⟨⟨Z1041,(R (R Z7651 u34 34) u98 98),Z1041,Z1041⟩,Z2058,(R (R Z3102 u108 108) u123 123),Z4360⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4708,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1357 u74 74) u89 89),Z2403,Z3308⟩,⟨⟨(R u10 Z482 10),(R Z5671 u36 36),(R u10 Z482 10),(R u10 Z482 10)⟩,Z1536,(R Z2644 u123 123),Z3694⟩,⟨⟨Z894,(R (R Z7301 u16 16) u80 80),Z894,Z894⟩,(R u37 Z1879 37),Z2897,Z4132⟩,⟨⟨Z1113,(R (R Z7755 u34 34) u98 98),Z1113,Z1113⟩,(R u44 Z2175 44),Z3172,Z4444⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5018 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u27 Z1400 27),Z2437,Z3376⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5765 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u27 Z1560 27),Z2686,Z3817⟩,⟨⟨Z932,(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),Z932,Z932⟩,(R u101 Z1940 101),(R u121 Z2933 121),(R Z4216 u36 36)⟩,⟨Z1138,(R u44 Z2239 44),Z3197,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5144 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1470 u25 25),(R u121 Z2516 121),Z3512⟩,⟨⟨(R u10 Z677 10),(R Z5849 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,(R Z1630 u16 16),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨⟨Z1010,(R (R Z7482 u16 16) u80 80),Z1010,Z1010⟩,(R u101 Z1997 101),(R u121 Z2975 121),Z4292⟩,⟨Z1212,(R u101 Z2320 101),Z3240,(R Z4580 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4600,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1229,Z2341,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨(R u72 Z336 72),Z5214,(R u72 Z336 72),(R u72 Z336 72)⟩,(R u85 Z1487 85),Z2554,Z3547⟩,⟨⟨(R u10 Z688 10),Z5872,(R u10 Z688 10),(R u10 Z688 10)⟩,(R Z1653 u80 80),Z2771,Z3879⟩,⟨⟨Z1027,(R (R Z7525 u34 34) u98 98),Z1027,Z1027⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2980 121),Z4312⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4668,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u72 Z1246 72),Z2379,Z3295⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z5469 u36 36) u56 56),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,Z1516,(R Z2592 u98 98),Z3616⟩,⟨⟨(R Z771 u80 80),(R (R Z6995 u34 34) u98 98),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1815,Z2801,Z4080⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7693 u34 34) u98 98),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u121 Z2109 121),(R u57 Z3117 57),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4724,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1380 91),Z2418,Z3315⟩,⟨⟨(R u91 Z544 91),(R Z5734 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1542,Z2656,Z3749⟩,⟨⟨Z906,(R (R Z7356 u34 34) u98 98),Z906,Z906⟩,(R u101 Z1892 101),Z2902,Z4156⟩,⟨(R u85 Z1123 85),(R (R Z2220 u108 108) u123 123),Z3180,Z4464⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5029,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1422 91),(R u44 Z2446 44),Z3385⟩,⟨⟨Z642,(R Z5778 u36 36),Z642,Z642⟩,(R u91 Z1586 91),Z2691,Z3830⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1962 37),(R u57 Z2947 57),Z4244⟩,⟨Z1148,(R u37 Z2285 37),Z3203,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1234,(R Z2353 u38 38),Z3268⟩,⟨⟨(R u72 Z383 72),(R Z5270 u36 36),(R u72 Z383 72),(R u72 Z383 72)⟩,Z1501,(R Z2565 u34 34),Z3566⟩,⟨⟨Z705,(R (R Z6819 u34 34) u98 98),Z705,Z705⟩,(R Z1658 u80 80),(R (R Z2779 u38 38) u56 56),Z3883⟩,⟨⟨Z1031,(R (R Z7633 u34 34) u98 98),Z1031,Z1031⟩,(R u72 Z2047 72),Z3052,Z4328⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4680 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u10 Z1324 10),Z2386,Z3300⟩,⟨⟨(R u65 Z450 65),Z5481,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1528,(R u55 Z2606 55),Z3645⟩,⟨⟨(R Z775 u80 80),(R (R Z7085 u34 34) u98 98),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1854,Z2805,Z4096⟩,⟨⟨Z1106,(R (R Z7737 u34 34) u98 98),Z1106,Z1106⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3142 121),Z4412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4957,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1390 91),Z2428,Z3351⟩,⟨⟨(R u91 Z557 91),(R Z5747 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1546,Z2678,Z3776⟩,⟨⟨Z921,(R (R Z7403 u16 16) u80 80),Z921,Z921⟩,(R u101 Z1898 101),(R Z2909 u119 119),Z4172⟩,⟨(R u85 Z1128 85),(R u44 Z2226 44),Z3186,Z4480⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5065,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1426 91),Z2463,Z3420⟩,⟨⟨Z660,(R Z5788 u36 36),Z660,Z660⟩,(R u91 Z1596 91),Z2697,Z3858⟩,⟨⟨(R u91 Z977 91),(R (R Z7456 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u55 (R u37 Z1972 37) 55),(R u57 Z2951 57),Z4264⟩,⟨(R u85 Z1176 85),(R u101 Z2304 101),Z3207,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4632,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1238,Z2365,Z3276⟩,⟨⟨(R u72 Z391 72),(R (R Z5378 u36 36) u56 56),(R u72 Z391 72),(R u72 Z391 72)⟩,Z1505,Z2574,Z3574⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z6922 u34 34) u98 98),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2790,(R Z3934 u36 36)⟩,⟨⟨Z1037,(R (R Z7647 u34 34) u98 98),Z1037,Z1037⟩,(R u72 Z2055 72),(R (R Z3099 u108 108) u123 123),Z4348⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4696 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1354 u74 74) u89 89),Z2394,Z3304⟩,⟨⟨(R u10 Z475 10),(R Z5550 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1532,Z2636,Z3689⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7132 u34 34) u98 98),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1867 u98 98),(R (R u55 Z2830 55) u56 56),Z4116⟩,⟨⟨Z1110,(R (R Z7744 u34 34) u98 98),Z1110,Z1110⟩,(R (R Z2168 u74 74) u98 98),Z3155,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5003,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1396 27),Z2434,Z3372⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5752,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,(R u27 Z1554 27),Z2683,Z3810⟩,⟨⟨Z929,(R (R (R (R Z7424 u16 16) u34 34) u80 80) u98 98),Z929,Z929⟩,(R u101 Z1933 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4188⟩,⟨Z1132,(R u44 Z2233 44),Z3193,Z4504⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5111 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1430 91),(R (R Z2486 u80 80) u108 108),Z3491⟩,⟨⟨(R Z670 u69 69),Z5820,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1621,(R u55 (R u37 Z2714 37) 55),Z3862⟩,⟨⟨Z1002,(R (R Z7474 u16 16) u80 80),Z1002,Z1002⟩,(R u101 Z1986 101),(R u57 Z2956 57),Z4280⟩,⟨Z1201,(R u101 Z2313 101),(R u55 Z3213 55),(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1242,Z2371,Z3291⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5387,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,Z1512,Z2585,Z3593⟩,⟨⟨Z739,(R (R Z6972 u34 34) u98 98),Z739,Z739⟩,(R Z1788 u36 36),Z2795,Z4064⟩,⟨⟨(R u85 Z1070 85),(R (R Z7688 u34 34) u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u57 Z2070 57),(R (R Z3103 u108 108) u123 123),Z4364⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4712 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1358 u74 74) u89 89),Z2406,Z3310⟩,⟨⟨(R u10 Z485 10),(R Z5709 u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,Z1537,(R (R Z2646 u119 119) u123 123),Z3696⟩,⟨⟨Z896,(R (R Z7303 u16 16) u80 80),Z896,Z896⟩,(R u37 Z1885 37),Z2898,Z4140⟩,⟨⟨Z1114,(R (R Z7756 u34 34) u98 98),Z1114,Z1114⟩,Z2188,Z3173,Z4448⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5020 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u27 Z1401 27),Z2438,Z3378⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z5767 u36 36),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R u27 Z1565 27),Z2687,Z3818⟩,⟨⟨Z933,(R (R Z7440 u16 16) u80 80),Z933,Z933⟩,(R u101 Z1941 101),(R u121 Z2939 121),Z4220⟩,⟨Z1139,(R u44 Z2242 44),Z3198,Z4520⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z5156 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u85 Z1475 85),(R u121 Z2529 121),Z3515⟩,⟨⟨(R u10 Z678 10),Z5850,(R u10 Z678 10),(R u10 Z678 10)⟩,(R Z1631 u16 16),(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨⟨Z1011,(R (R Z7502 u34 34) u98 98),Z1011,Z1011⟩,(R u101 Z1999 101),(R u121 Z2976 121),Z4296⟩,⟨(R (R Z1224 u8 8) u56 56),(R u101 Z2322 101),(R (R Z3258 u119 119) u123 123),(R Z4584 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17816 ok17816)
