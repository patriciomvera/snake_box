import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999920173121560) (lf 57349) (lf 57349)) (node (lf 3020251149) (lf 16912449648) (lf 3020251149) (lf 3020251149)) (node (lf 1810525) (lf 891794095449096212) (lf 1810525) (lf 1810525)) (lf 17114816731)) (node (node (lf 95667109314694) (lf 1135014320159031342) (lf 95667109314694) (lf 95667109314694)) (node (lf 516135) (lf 837768494254080052) (lf 516135) (lf 516135)) (node (lf 1153045214564942040) (lf 1071950177185169450) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304224751841)) (node (node (lf 15944730714125) (lf 963886877818667092) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559281) (lf 5903624711100845686792) (lf 17248559281) (lf 17248559281)) (node (lf 128108608659657) (lf 9445804950002544263272) (lf 128108608659657) (lf 128108608659657)) (lf 3244331)) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 121510599237843) (lf 1071953475719790604) (lf 121510599237843) (lf 121510599237843)) (lf 62129722499121) (lf 3424633))) (node (node (node (lf 1204363) (lf 107212853608476) (lf 1204363) (lf 1204363)) (node (lf 129754184655012) (lf 9371756723147742019612) (lf 129754184655012) (lf 129754184655012)) (node (lf 1135030266232471708) (lf 655386) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1153060609606975724)) (node (node (lf 83418980840614172431630340) (lf 1144013270727770164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959775259) (lf 900822187572265018) (lf 3959775259) (lf 3959775259)) (node (lf 130307766132963) (lf 8781641067768174051376) (lf 130307766132963) (lf 130307766132963)) (lf 3383707)) (node (node (lf 121506840682645) (lf 1135024763170685014) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035937878814244998) (lf 118756383326216) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726059) (lf 3195197)) (node (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 122610110882003) (lf 127550328799244) (lf 122610110882003) (lf 122610110882003)) (lf 1859795) (lf 13087506460))) (node (node (node (lf 1105927) (lf 878300894658461736) (lf 1105927) (lf 1105927)) (node (lf 130853696299150) (lf 1144001175227334686) (lf 130853696299150) (lf 130853696299150)) (node (lf 140202699579551) (lf 118757993938976) (lf 140202699579551) (lf 140202699579551)) (lf 140754603065566)) (node (node (lf 1253401) (lf 1144016569262653498) (lf 1253401) (lf 1253401)) (node (lf 8389091357) (lf 954873079682203720) (lf 8389091357) (lf 8389091357)) (node (lf 128108608643271) (lf 17180917840) (lf 128108608643271) (lf 128108608643271)) (lf 3293455)) (node (node (lf 14899478687) (lf 1144039662764933220) (lf 14899478687) (lf 14899478687)) (node (lf 128106595147913) (lf 1062927584632881164) (lf 128106595147913) (lf 128106595147913)) (lf 138554371817644) (lf 3342673)) (node (node (lf 10920940892388331929636) (lf 123157382692916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933972287513) (lf 96766553096206) (lf 48933972287513) (lf 48933972287513)) (lf 16980549845) (lf 14228217940))) (node (node (node (lf 9740205152083657170948) (lf 878300894926897196) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 70925010280529) (lf 130852890460196) (lf 70925010280529) (lf 70925010280529)) (lf 70926889525345)) (node (node (lf 14563877013) (lf 1116998270033264704) (lf 14563877013) (lf 14563877013)) (node (lf 4362592303) (lf 1117018059967430756) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755017) (lf 1062958370958999622) (lf 66527500755017) (lf 66527500755017)) (lf 3326235)) (node (node (lf 106113677910169) (lf 1144052853146370172) (lf 106113677910169) (lf 106113677910169)) (node (lf 893021) (lf 10737680396) (lf 893021) (lf 893021)) (lf 131407344877742) (lf 3359079)) (node (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311307448473) (lf 8191075026037589147668) (lf 119311307448473) (lf 119311307448473)) (lf 141303956283609) (lf 702645114081869848)))) (node (node (node (node (lf 286727) (lf 774704907143184412) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 139654889193596) (lf 26941055082509) (lf 26941055082509)) (node (lf 139103322218715) (lf 1044916484390387732) (lf 139103322218715) (lf 139103322218715)) (lf 9372081034554964132026)) (node (node (lf 1543675923) (lf 900818890849321012) (lf 1543675923) (lf 1543675923)) (node (lf 1482921) (lf 8265006135112823734324) (lf 1482921) (lf 1482921)) (node (lf 6913040483) (lf 118759067680816) (lf 6913040483) (lf 6913040483)) (lf 1157564759124410560)) (node (node (lf 51129237069837) (lf 116557561593940) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630403) (lf 8559955857719852957704) (lf 1630403) (lf 1630403)) (lf 128108608430249) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510599237781) (lf 14764703756) (lf 121510599237781) (lf 121510599237781)) (lf 70926083956785) (lf 3539321))) (node (node (node (lf 1597587) (lf 756691608145297438) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 9371783744745506291740) (lf 61026184060967) (lf 61026184060967)) (node (lf 69825498701855) (lf 15838576666) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 99516339658901) (lf 900822189384204346) (lf 99516339658901) (lf 99516339658901)) (node (lf 2048187) (lf 8412616123096857378880) (lf 2048187) (lf 2048187)) (node (lf 130307766132901) (lf 118760544075846) (lf 130307766132901) (lf 130307766132901)) (lf 3260681)) (node (node (lf 14765236372) (lf 123158389456992) (lf 14765236372) (lf 14765236372)) (node (lf 48933703852103) (lf 891787498379329544) (lf 48933703852103) (lf 48933703852103)) (lf 15772442795) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 136350985551916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 999917878962176198) (lf 999920069864292364) (lf 999917878962176198) (lf 999917878962176198)) (lf 8121131109) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 900812293779554344) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 900812291967615016) (lf 62125695688749) (lf 62125695688749)) (node (lf 1144036915530088606) (lf 1044923081460154400) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841393)) (node (node (lf 48930482233365) (lf 954868683447631936) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362444829) (lf 1008916275210747976) (lf 4362444829) (lf 4362444829)) (node (lf 130857454854370) (lf 127558113624156) (lf 130857454854370) (lf 130857454854370)) (lf 3277077)) (node (node (lf 18144022470681) (lf 1117019164512288870) (lf 18144022470681) (lf 18144022470681)) (node (lf 127556839325832) (lf 9932275724) (lf 127556839325832) (lf 127556839325832)) (lf 69826572574823) (lf 3162463)) (node (node (lf 97318121808009) (lf 109963645616186) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709622509781) (lf 127552879132686) (lf 123709622509781) (lf 123709622509781)) (lf 991351) (lf 15033524320))) (node (node (node (lf 7379454317793297612932) (lf 900827139401121836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318457409704) (lf 8486511174787770613804) (lf 97318457409704) (lf 97318457409704)) (node (lf 106390194929471084095537232) (lf 96768432144426) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70926621089857)) (node (node (lf 972865490711117960) (lf 1144019867797536832) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523341883) (lf 1144050653250650224) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 999917870841004112) (lf 62129454227529) (lf 62129454227529)) (lf 3277089)) (node (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 62128917192777) (lf 11006148620) (lf 62128917192777) (lf 62128917192777)) (lf 70926084202605) (lf 3211631)) (node (node (lf 102816082665643) (lf 138551887888456) (lf 102816082665643) (lf 102816082665643)) (node (lf 136903761928345) (lf 765693305882492948) (lf 136903761928345) (lf 136903761928345)) (lf 141303956185305) (lf 810731505138958360)))) (node (node (node (node (lf 1138821) (lf 864776899690758172) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 756690506821730332) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103322218709) (lf 8560289130689348747284) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237)) (node (node (lf 1220629) (lf 1008905281906409524) (lf 1220629) (lf 1220629)) (node (lf 1581209) (lf 1008905280094470196) (lf 1581209) (lf 1581209)) (node (lf 15504007331) (lf 130853695766576) (lf 15504007331) (lf 15504007331)) (lf 1157563659344150720)) (node (node (lf 51129505521685) (lf 1135023663659057236) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687899719) (lf 90169080578056) (lf 56630687899719) (lf 56630687899719)) (lf 136904835670185) (lf 3309873)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (node (lf 1098997070630109332) (lf 15972810764) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 958563) (lf 3359103))) (node (node (node (lf 1409359877) (lf 963857191004717086) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 1576329145255452702) (lf 122052099571738) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 115457138711701987074490430)) (node (node (lf 7822230220957885309074) (lf 963872584167505978) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362559533) (lf 9298167925027583557696) (lf 4362559533) (lf 4362559533)) (node (lf 1099005867797004452) (lf 130855172161606) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195149)) (node (node (lf 52229017165851) (lf 1135030264486920288) (lf 52229017165851) (lf 52229017165851)) (node (lf 48933166964745) (lf 999873890375827464) (lf 48933166964745) (lf 48933166964745)) (lf 62129722662957) (lf 3260743)) (node (node (lf 6912548903) (lf 109962840309806) (lf 6912548903) (lf 6912548903)) (node (lf 122060220809414) (lf 5903624714399380570126) (lf 122060220809414) (lf 122060220809414)) (lf 8389566549) (lf 12080734260))) (node (node (node (lf 1122313) (lf 1026927928699289640) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 1116985074618597416) (lf 62125695672361) (lf 62125695672361)) (node (lf 70925010329689) (lf 96768029491236) (lf 70925010329689) (lf 70925010329689)) (lf 70927023808609)) (node (node (lf 10330573011789929414664) (lf 1008911878976176192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389042205) (lf 1117002666804641864) (lf 8389042205) (lf 8389042205)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841)) (lf 3408153)) (node (node (lf 10625612834976808796184) (lf 136352529055856) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925315) (lf 213004) (lf 1925315) (lf 1925315)) (lf 1648386740367253606) (lf 3318163)) (node (node (lf 128104447385737) (lf 109964048269376) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709622509769) (lf 9445777878926756741134) (lf 123709622509769) (lf 123709622509769)) (lf 2039929) (lf 1138800))) (node (node (node (lf 1400971) (lf 1144021519279570988) (lf 1400971) (lf 1400971)) (node (lf 434227) (lf 837765195719196718) (lf 434227) (lf 434227)) (node (lf 123710025212065) (lf 118758665027626) (lf 123710025212065) (lf 123710025212065)) (lf 116061638510497148122693696)) (node (node (lf 1270046982769180699) (lf 1008916280780783688) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1581121) (lf 666607512983797768) (lf 1581121) (lf 1581121)) (node (lf 57731139051561) (lf 1153042459476590672) (lf 57731139051561) (lf 57731139051561)) (lf 3227941)) (node (node (lf 1008911880453079196) (lf 105563585773596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698586323) (lf 11408850956) (lf 14698586323) (lf 14698586323)) (lf 62129856913489) (lf 3309935)) (node (node (lf 8633913991695749628042) (lf 136354475212896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9150593986187843141784) (lf 8560081965106489327636) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2056315) (lf 954846693215076376)))) (node (node (node (node (lf 1138823) (lf 954848892238331932) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 6862999529118679597084) (lf 130303739125925) (lf 130303739125925)) (node (lf 1135030266232520916) (lf 1044923081459761178) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719069)) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039961) (lf 1144013269855240244) (lf 2039961) (lf 2039961)) (node (lf 13134604257418583777378) (lf 1044931877553176624) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3318163)) (node (node (lf 1946329101) (lf 1035945571368353878) (lf 1946329101) (lf 1946329101)) (node (lf 1468229559387742214) (lf 96766150443016) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1117020815994978472) (lf 3522869)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232775721031) (lf 1153030364848504844) (lf 52232775721031) (lf 52232775721031)) (lf 2007267) (lf 3309953))) (node (node (node (lf 2483200005) (lf 86870747643934) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1026906484464451612) (lf 131403384971407) (lf 131403384971407)) (node (lf 140202833862871) (lf 738678305187987488) (lf 140202833862871) (lf 140202833862871)) (lf 140204578824415)) (node (node (lf 2080579607) (lf 107214866874426) (lf 2080579607) (lf 2080579607)) (node (lf 3959857181) (lf 1144019866925006912) (lf 3959857181) (lf 3959857181)) (node (lf 61029942616135) (lf 14898937936) (lf 61029942616135) (lf 61029942616135)) (lf 3162383)) (node (node (lf 52228882915343) (lf 125353654616164) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729796874249) (lf 78067070517260) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639725) (lf 3211601)) (node (node (lf 26940786647049) (lf 11677859886) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526963769431) (lf 720654011073822734) (lf 66526963769431) (lf 66526963769431)) (lf 16980582645) (lf 12886040640))) (node (node (node (lf 9740205143286557491204) (lf 1116999921246863400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124826914795126824) (lf 7084360466799689891884) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 70925010329633) (lf 120957285662756) (lf 70925010329633) (lf 70925010329633)) (lf 70927023611969)) (node (node (lf 10805780629) (lf 1035933476740448320) (lf 10805780629) (lf 10805780629)) (node (lf 11658900736126495326236) (lf 1144037459111051360) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 57731273498665) (lf 140753461313646) (lf 57731273498665) (lf 57731273498665)) (lf 3195163)) (node (node (lf 10625756967207516209176) (lf 139651063988336) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 128657491771530) (lf 120952453283852) (lf 128657491771530) (lf 128657491771530)) (lf 131407411994799) (lf 3514795)) (node (node (lf 15637749897) (lf 138551351017536) (lf 15637749897) (lf 15637749897)) (node (lf 123709622493385) (lf 990873288056193044) (lf 123709622493385) (lf 123709622493385)) (lf 13872528070710259515480) (lf 16912572540))) (node (node (node (lf 148437156880390) (lf 1026927929101942830) (lf 148437156880390) (lf 148437156880390)) (node (lf 3557072917) (lf 1144009971320356910) (lf 3557072917) (lf 3557072917)) (node (lf 141302345474265) (lf 140748897910826) (lf 141302345474265) (lf 141302345474265)) (lf 141304359002305)) (node (node (lf 18143888236565) (lf 1117002668079775816) (lf 18143888236565) (lf 18143888236565)) (node (lf 8657575969) (lf 990866690986311688) (lf 8657575969) (lf 8657575969)) (node (lf 66527500509225) (lf 1071984262045827152) (lf 66527500509225) (lf 66527500509225)) (lf 3408169)) (node (node (lf 2885984291) (lf 123155772080156) (lf 2885984291) (lf 2885984291)) (node (lf 1744981) (lf 11811553292) (lf 1744981) (lf 1744981)) (lf 62129856716849) (lf 3482023)) (node (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 16846135515) (lf 120956211920916) (lf 16846135515) (lf 16846135515)) (lf 16980599019) (lf 1035911486507892760))))) (node (node (node (node (node (lf 155653) (lf 1134990678310223896) (lf 155653) (lf 155653)) (node (lf 7315234859) (lf 17046683760) (lf 7315234859) (lf 7315234859)) (node (lf 68725987057749) (lf 972858889278717972) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 95668115988618) (lf 878304193998700596) (lf 95668115988618) (lf 95668115988618)) (node (lf 319511) (lf 9297996781644673400884) (lf 319511) (lf 319511)) (node (lf 1013431976714764448) (lf 9445777894319919530026) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 141304224751809)) (node (node (lf 1946378261) (lf 1008922874092453972) (lf 1946378261) (lf 1946378261)) (node (lf 17248559265) (lf 81372987424776) (lf 17248559265) (lf 17248559265)) (lf 128108608659625) (lf 3260715)) (node (node (lf 55528894308389) (lf 138548935098396) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311307530389) (lf 13288128524) (lf 119311307530389) (lf 119311307530389)) (lf 70926084153425) (lf 3449251))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 1826911) (lf 14764703770) (lf 1826911) (lf 1826911)) (lf 1153060609606975708)) (node (node (lf 83418980840616371454885892) (lf 1144021519816441908) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576050203) (lf 9298059835337991585850) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 8781650074967428808752) (lf 128108474425509) (lf 128108474425509)) (lf 3178761)) (node (node (lf 10738704532) (lf 1144031962425442390) (lf 10738704532) (lf 10738704532)) (node (lf 8486466154191170060422) (lf 120955406614536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943843) (lf 3309885)) (node (node (lf 6641602578041397330052) (lf 109962706092076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311441748167) (lf 130849266335756) (lf 119311441748167) (lf 119311441748167)) (lf 137455329886418) (lf 10604339230))) (node (node (node (lf 1006706695) (lf 878304193193394216) (lf 1006706695) (lf 1006706695)) (node (lf 130853629149326) (lf 810740299420041256) (lf 130853629149326) (lf 130853629149326)) (node (lf 1144037465621479638) (lf 122056528871456) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204511707358)) (node (node (lf 18143619768341) (lf 1144021520219095098) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362510381) (lf 8486466154184659615816) (lf 4362510381) (lf 4362510381)) (node (lf 131407277777095) (lf 122060286967896) (lf 131407277777095) (lf 131407277777095)) (lf 3326223)) (node (node (lf 122056529404046) (lf 126453166243942) (lf 122056529404046) (lf 122056529404046)) (node (lf 128107668906121) (lf 1152999578522468364) (lf 128107668906121) (lf 128107668906121)) (lf 1135037413930598572) (lf 3391829)) (node (node (lf 10920940892388331929608) (lf 12080513076) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 66526426865689) (lf 792711605111881742) (lf 66526426865689) (lf 66526426865689)) (lf 16980549813) (lf 14228676692))) (node (node (node (lf 756688309476966532) (lf 837764098019508268) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 9297996777246626889772) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287299617) (lf 999889283538616356) (lf 53332287299617) (lf 53332287299617)) (lf 70926889525313)) (node (node (lf 10805780617) (lf 1116999922857476160) (lf 10805780617) (lf 10805780617)) (node (lf 4362592287) (lf 1144039658134306916) (lf 4362592287) (lf 4362592287)) (node (lf 66527500754985) (lf 1071965570347958342) (lf 66527500754985) (lf 66527500754985)) (lf 3178785)) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 761869) (lf 87966299193356) (lf 761869) (lf 761869)) (lf 139654017663150) (lf 3424615)) (node (node (lf 1342097980676988962) (lf 126457259802696) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 136904298930377) (lf 90169885884436) (lf 136904298930377) (lf 136904298930377)) (lf 17249018101) (lf 756688309610414104)))) (node (node (node (node (lf 286739) (lf 878296495806578716) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 8265042148516679974936) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709890977949) (lf 1071938082557263892) (lf 123709890977949) (lf 123709890977949)) (lf 2072701)) (node (node (lf 1812111379) (lf 900827139937992756) (lf 1812111379) (lf 1812111379)) (node (lf 1482905) (lf 864790092018352180) (lf 1482905) (lf 1482905)) (node (lf 15504023779) (lf 120958090969136) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 6241361947) (lf 116561319690324) (lf 6241361947) (lf 6241361947)) (node (lf 1728707) (lf 9127018504) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3211569)) (node (node (lf 88255274414891845003001860) (lf 95668786282536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134705007206549) (lf 14898937868) (lf 134705007206549) (lf 134705007206549)) (lf 111225898279995991999184976) (lf 3187075))) (node (node (node (lf 1597603) (lf 810734803673841694) (lf 1597603) (lf 1597603)) (node (lf 61026184060943) (lf 8265006121918684200988) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825364418591) (lf 15972810778) (lf 69825364418591) (lf 69825364418591)) (lf 70927023726687)) (node (node (lf 117108525703317) (lf 900827140340645946) (lf 117108525703317) (lf 117108525703317)) (node (lf 16778748074) (lf 9371900858127027437632) (lf 16778748074) (lf 16778748074)) (node (lf 134706081079461) (lf 120959567364166) (lf 134706081079461) (lf 134706081079461)) (lf 3293449)) (node (node (lf 120957017759892) (lf 1117015862219309152) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729796874311) (lf 7969885227341442498568) (lf 57729796874311) (lf 57729796874311)) (lf 16846250155) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 122060287959250) (lf 1044956066809085964) (lf 122060287959250) (lf 122060287959250)) (lf 8121131093) (lf 11543863340))) (node (node (node (lf 9597689991) (lf 954855489308098600) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 9150485872852442087464) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843297) (lf 1153009474127659040) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 48929945329673) (lf 954870336271843392) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389140525) (lf 8486529204579442917448) (lf 8389140525) (lf 8389140525)) (node (lf 127558852821190) (lf 129757136912476) (lf 127558852821190) (lf 127558852821190)) (lf 3293461)) (node (node (lf 35736342749213) (lf 1135033563021803622) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044953874296258696) (lf 81369229328396) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856897071) (lf 3211615)) (node (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311441764553) (lf 130851414065166) (lf 119311441764553) (lf 119311441764553)) (lf 1040503) (lf 15033983072))) (node (node (node (lf 900812294652502150) (lf 1008913530458210348) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995961004) (lf 9298167914032467279916) (lf 105564995961004) (lf 105564995961004)) (node (lf 106390194929471084095537184) (lf 792726998274670634) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 70926620958785)) (node (node (lf 32437673631771) (lf 1144021520621748288) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1144052852273938544) (lf 4228243487) (lf 4228243487)) (node (lf 62129454227497) (lf 1044953867785797712) (lf 62129454227497) (lf 62129454227497)) (lf 3326241)) (node (node (lf 123708011454617) (lf 95667980976156) (lf 123708011454617) (lf 123708011454617)) (node (lf 1513271053890756680) (lf 90165322481676) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 62129856946257) (lf 3244399)) (node (node (lf 8633859947400709554314) (lf 139651399532616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8265118743802991411352) (lf 8117333085738890510356) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249018089) (lf 837753102903230488)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 6641602571436743295004) (lf 7315234829) (lf 7315234829)) (node (lf 123709890928797) (lf 10737680410) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221)) (node (node (lf 29139004497941) (lf 1008913530995081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 2040001) (lf 9298167918430513791028) (lf 2040001) (lf 2040001)) (node (lf 8634112179769926238370) (lf 140749300564016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139)) (node (node (lf 2214830093) (lf 1144030862913814612) (lf 2214830093) (lf 2214830093)) (node (lf 1468229559387750471) (lf 738665111048454152) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1117020816129425608) (lf 3326257)) (node (node (lf 125905424130211) (lf 11275206696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1098999269653364884) (lf 17180917772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 958547) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1008893187278503966) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510351) (lf 1008892085954936860) (lf 97318524510351) (lf 97318524510351)) (node (lf 12913288357932668993566) (lf 130849266335770) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 141304358985967)) (node (node (lf 7822230218758660702340) (lf 1008908580441292858) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362559517) (lf 9371954901322555981888) (lf 4362559517) (lf 4362559517)) (node (lf 1099008066820260004) (lf 140750776959046) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301)) (node (node (lf 52229017165847) (lf 1144037459983581280) (lf 52229017165847) (lf 52229017165847)) (node (lf 57729259986953) (lf 1044909887320621064) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930605) (lf 3293511)) (node (node (lf 6912598055) (lf 116559910174766) (lf 6912598055) (lf 6912598055)) (node (lf 1777753) (lf 666610815545278478) (lf 1777753) (lf 1777753)) (lf 8389566517) (lf 13087703092))) (node (node (node (lf 22541666164743) (lf 1035935127954047016) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446957) (lf 1144006672785473576) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018337) (lf 792723699739787300) (lf 53332690018337) (lf 53332690018337)) (lf 70927023808577)) (node (node (lf 10330573015638421454856) (lf 1008913531800387648) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8388976669) (lf 1008922872280514644) (lf 8388976669) (lf 8388976669)) (node (lf 62129454243941) (lf 130857453863016) (lf 62129454243941) (lf 62129454243941)) (lf 3490073)) (node (node (lf 10625756950164884652056) (lf 138547794247792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925339) (lf 108856348983308) (lf 1925339) (lf 1925339)) (lf 1648379043718676526) (lf 3342687)) (node (node (lf 11879653513) (lf 123158187999296) (lf 11879653513) (lf 11879653513)) (node (lf 136904298930391) (lf 720657306387431444) (lf 136904298930391) (lf 136904298930391)) (lf 70926621024345) (lf 1597552))) (node (node (node (lf 1206988891270258692) (lf 878300895061114926) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 483379) (lf 864786793483468846) (lf 483379) (lf 483379)) (node (lf 141302345490649) (lf 127554758180906) (lf 141302345490649) (lf 141302345490649)) (lf 116061638510494949099438144)) (node (node (lf 1270046982634954770) (lf 1035937874786959432) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 35738356162593) (lf 74768535617544) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642313) (lf 1044957166320730192) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)) (node (node (lf 1008911880453079192) (lf 109961632350236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14698602707) (lf 93463857414156) (lf 14698602707) (lf 14698602707)) (lf 62129856913457) (lf 3342703)) (node (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 9150593986187708924056) (lf 8781442893991406600212) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523849851) (lf 963853892469833752)))) (node (node (node (node (lf 1204359) (lf 963856091493089308) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 7084360458003596869660) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008927827197329564) (lf 93463857414170) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224653533)) (node (node (lf 83417800140907063963435012) (lf 107214464221236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1116998272785121432) (lf 8265006138411358617658) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 107598678076773038304280612) (lf 1071953475720052784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479)) (node (node (lf 51129237020685) (lf 117657073221718) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 8560081958509419560968) (lf 127008023060679) (lf 127008023060679)) (lf 16040960235) (lf 3359031)) (node (node (lf 125906229469349) (lf 95669054717996) (lf 125906229469349) (lf 125906229469349)) (node (lf 52232641372183) (lf 118753162035212) (lf 52232641372183) (lf 52232641372183)) (lf 2007251) (lf 10201686040))) (node (node (node (lf 10000343173) (lf 107212987826206) (lf 10000343173) (lf 10000343173)) (node (lf 96768768688270) (lf 1116978477548830748) (lf 96768768688270) (lf 96768768688270)) (node (lf 123710025162911) (lf 96767761055776) (lf 123710025162911) (lf 123710025162911)) (lf 1153061709118554334)) (node (node (lf 5838675991) (lf 1116994971498381370) (lf 5838675991) (lf 5838675991)) (node (lf 8389091381) (lf 9298276011418640646208) (lf 8389091381) (lf 8389091381)) (node (lf 61029808136231) (lf 15570108496) (lf 61029808136231) (lf 61029808136231)) (lf 3211535)) (node (node (lf 122606352326799) (lf 125357412712548) (lf 122606352326799) (lf 122606352326799)) (node (lf 57730333745161) (lf 792711602964119564) (lf 57730333745161) (lf 57730333745161)) (lf 139104127590573) (lf 3244369)) (node (node (lf 57727649128485) (lf 102266661453876) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526426882121) (lf 738668409583337486) (lf 66526426882121) (lf 66526426882121)) (lf 16712114405) (lf 13087801408))) (node (node (node (lf 9740205152082650513412) (lf 1135014319756378152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333678124) (lf 8264952087519248678956) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332555800657) (lf 122056797306916) (lf 53332555800657) (lf 53332555800657)) (lf 70926889590897)) (node (node (lf 119307817394325) (lf 1035935129564659776) (lf 119307817394325) (lf 119307817394325)) (node (lf 11658900732827557789724) (lf 9372063005305799114848) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 66528037642343) (lf 972886377069412422) (lf 66528037642343) (lf 66528037642343)) (lf 3244315)) (node (node (lf 88521357631641) (lf 1135043458626453624) (lf 88521357631641) (lf 88521357631641)) (node (lf 761937) (lf 122052099129356) (lf 761937) (lf 761937)) (lf 140203773485231) (lf 3375461)) (node (node (lf 1044931881915941000) (lf 139650862661696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 136904298930389) (lf 87970862596116) (lf 136904298930389) (lf 136904298930389)) (lf 13872496543863466164312) (lf 16913031292))) (node (node (node (lf 148437157003279) (lf 95666840666158) (lf 148437157003279) (lf 148437157003279)) (node (lf 11363716796102272647188) (lf 7084387492795500675124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890961569) (lf 891806190077001770) (lf 123709890961569) (lf 123709890961569)) (lf 141304358969569)) (node (node (lf 18143888236557) (lf 1135017070347386952) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862469153) (lf 1044909887320064008) (lf 70922862469153) (lf 70922862469153)) (node (lf 108807456308923179341512744) (lf 1153049056546455632) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321)) (node (node (lf 11476967587) (lf 125354795368476) (lf 11476967587) (lf 11476967587)) (node (lf 51133264076821) (lf 972874282441244684) (lf 51133264076821) (lf 51133264076821)) (lf 70926084186217) (lf 3252619)) (node (node (lf 3020251173) (lf 15435956326) (lf 3020251173) (lf 3020251173)) (node (lf 14967070931) (lf 127553281785876) (lf 14967070931) (lf 14967070931)) (lf 16980599003) (lf 83572212760600))))) (node (node (node (node (node (lf 286725) (lf 711654512359882780) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 138555109113976) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555767837) (lf 990873288056635412) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 783713206178758790) (lf 864790093830291508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544167936022) (lf 7379562419573154644020) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1153045214564909216) (lf 108863462883376) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304224555201)) (node (node (lf 51129237069845) (lf 1008922877850550356) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197630113) (lf 666607517010395144) (lf 141300197630113) (lf 141300197630113)) (lf 136904835915977) (lf 3309867)) (node (node (lf 88253503491431971867082756) (lf 139648446742556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510330785941) (lf 655372) (lf 121510330785941) (lf 121510330785941)) (lf 70926084153393) (lf 3473785))) (node (node (node (lf 1597579) (lf 1116999920441557020) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 7379535384781250838556) (lf 26941189349391) (lf 26941189349391)) (node (lf 69825498701911) (lf 14898937882) (lf 69825498701911) (lf 69825498701911)) (lf 1153060609606910172)) (node (node (lf 83418980840616371656237060) (lf 864793392365174842) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532074) (lf 1008908578629353530) (lf 1532074) (lf 1532074)) (node (lf 130307497681061) (lf 8781695110963702595632) (lf 130307497681061) (lf 130307497681061)) (lf 3211529)) (node (node (lf 120957017759892) (lf 1026943869671735392) (lf 120957017759892) (lf 120957017759892)) (node (lf 1035945575395639430) (lf 127552476479496) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846282987) (lf 3350935)) (node (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 122610110881991) (lf 140746078945292) (lf 122610110881991) (lf 122610110881991)) (lf 2007157) (lf 13087522846))) (node (node (node (lf 4764803079) (lf 864783496760524840) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 8265042157312772997160) (lf 1450033) (lf 1450033)) (node (lf 1008928926708973726) (lf 8560181050895361425440) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 2105473)) (node (node (lf 18143619768329) (lf 900825487919087680) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362510365) (lf 963880278936961096) (lf 4362510365) (lf 4362510365)) (node (lf 131407143526599) (lf 127557845188696) (lf 131407143526599) (lf 131407143526599)) (lf 3195157)) (node (node (lf 14899470478) (lf 126456924340326) (lf 14899470478) (lf 14899470478)) (node (lf 127557845983430) (lf 81365605449740) (lf 127557845983430) (lf 127557845983430)) (lf 138554371768492) (lf 3359063)) (node (node (lf 10920940892388331913224) (lf 138550545711156) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 66526963769369) (lf 9530114062) (lf 66526963769369) (lf 66526963769369)) (lf 16443547861) (lf 14362435670))) (node (node (node (lf 900803497552822404) (lf 878304193461829676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010280481) (lf 1062939679261327396) (lf 70925010280481) (lf 70925010280481)) (lf 70926889394241)) (node (node (lf 119307817394313) (lf 1135012668542779456) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523358271) (lf 1117019159479058534) (lf 8523358271) (lf 8523358271)) (node (lf 57731273269289) (lf 1153030364848586822) (lf 57731273269289) (lf 57731273269289)) (lf 3211553)) (node (node (lf 106113677893785) (lf 85772107743256) (lf 106113677893785) (lf 106113677893785)) (node (lf 892941) (lf 990879885126008844) (lf 892941) (lf 892941)) (lf 139654017630382) (lf 3309929)) (node (node (lf 1342104577880981547) (lf 13422690376) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 123709622395033) (lf 738671708118220820) (lf 123709622395033) (lf 123709622395033)) (lf 16712114409) (lf 878294296514854936)))) (node (node (node (node (lf 1161947396767268868) (lf 810733704162213916) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3288702989) (lf 900803495874592792) (lf 3288702989) (lf 3288702989)) (node (lf 121510733455517) (lf 1153002877057892372) (lf 121510733455517) (lf 121510733455517)) (lf 8658067565)) (node (node (lf 14161191059) (lf 954862086377865268) (lf 14161191059) (lf 14161191059)) (node (lf 2039989) (lf 9298023803242437673012) (lf 2039989) (lf 2039989)) (node (lf 15772459235) (lf 127555160834096) (lf 15772459235) (lf 15772459235)) (lf 1157564759124213952)) (node (node (lf 18143888187405) (lf 1117009265149542484) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 990866690986426376) (lf 1859779) (lf 1859779)) (lf 136904835899561) (lf 3244337)) (node (node (lf 88255274414894044026257412) (lf 105564391079976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1098999269854716114) (lf 15570108428) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 111225898279995991999184944) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 864777999202385950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585067) (lf 9298023790048298139676) (lf 61027123585067) (lf 61027123585067)) (node (lf 1576329145255452758) (lf 1044943972181000218) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 115457138711704186634747966)) (node (node (lf 6641530511650192507012) (lf 954865384912748602) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16778748074) (lf 1008911877164236864) (lf 16778748074) (lf 16778748074)) (node (lf 1099008067021611234) (lf 122059079008326) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326217)) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 8560181037701221892104) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 3211591)) (node (node (lf 8412526040113757855876) (lf 139649520484396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118761685926086) (lf 1153042459476590604) (lf 118761685926086) (lf 118761685926086)) (lf 8121131061) (lf 13087637548))) (node (node (node (lf 13355786375) (lf 954870334661230632) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688745) (lf 1026913081534218280) (lf 62125695688745) (lf 62125695688745)) (node (lf 70925010329693) (lf 93469494558756) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841345)) (node (node (lf 48930482233353) (lf 963875882702389312) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557138461) (lf 1026930673720262728) (lf 3557138461) (lf 3557138461)) (node (lf 130857454854342) (lf 127558247841886) (lf 130857454854342) (lf 130857454854342)) (lf 3227927)) (node (node (lf 35736342749209) (lf 1144040762276560998) (lf 35736342749209) (lf 35736342749209)) (node (lf 127557845983368) (lf 990873288056143884) (lf 127557845983368) (lf 127557845983368)) (lf 69826572574767) (lf 3277151)) (node (node (lf 11342749833) (lf 12483166266) (lf 11342749833) (lf 11342749833)) (node (lf 136903762043093) (lf 8560181040999756775438) (lf 136903762043093) (lf 136903762043093)) (lf 974951) (lf 15302418532))) (node (node (node (lf 900812294652502148) (lf 107213927350316) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564995961000) (lf 1144008871808729132) (lf 105564995961000) (lf 105564995961000)) (node (lf 123710025212121) (lf 108863060230186) (lf 123710025212121) (lf 123710025212121)) (lf 70926084087873)) (node (node (lf 10404224882845128286226) (lf 954873081494143048) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341871) (lf 417804) (lf 8523341871) (lf 8523341871)) (node (lf 66527500738633) (lf 1044956066809086032) (lf 66527500738633) (lf 66527500738633)) (lf 3178789)) (node (node (lf 864779649745649816) (lf 98966515908636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5839167571) (lf 1062939679260966924) (lf 5839167571) (lf 5839167571)) (lf 62129856946225) (lf 3260783)) (node (node (lf 8633913991695816810634) (lf 123159664394326) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 9150593986187843240088) (lf 96766955749396) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16712016089) (lf 864774700667502616)))) (node (node (node (node (lf 1335429) (lf 900805696709787676) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 6862963500321660567580) (lf 97318390292645) (lf 97318390292645)) (node (lf 139103322218653) (lf 87966299193370) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 1026919680415924276) (lf 46731190542357) (lf 46731190542357)) (node (lf 1384601) (lf 9371954894725486215220) (lf 1384601) (lf 1384601)) (node (lf 1876069) (lf 990888681219424304) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 51129505521677) (lf 1144030866671910996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1468220762355195910) (lf 8560027915313891016712) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1117020816129425576) (lf 3375413)) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (node (lf 1098999269854716052) (lf 108857020432396) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 1007715) (lf 3441023))) (node (node (node (lf 1409392645) (lf 1008913529518686238) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221931) (lf 9298167905236374257692) (lf 131403519221931) (lf 131403519221931)) (node (lf 1576329145188270110) (lf 140746078945306) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 141304358985951)) (node (node (lf 7822230220957683957892) (lf 1008913531397734458) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389140539) (lf 1116998268758130752) (lf 8389140539) (lf 8389140539)) (node (lf 1099008067021611172) (lf 14496235600) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260685)) (node (node (lf 52229017165839) (lf 1144037463741677664) (lf 52229017165839) (lf 52229017165839)) (node (lf 57730333810761) (lf 1152996279988125704) (lf 57730333810761) (lf 57730333810761)) (lf 139104127639781) (lf 3342663)) (node (node (lf 1384489) (lf 123156980039726) (lf 1384489) (lf 1384489)) (node (lf 66526426882133) (lf 9529671694) (lf 66526426882133) (lf 66526426882133)) (lf 7852564533) (lf 12483387450))) (node (node (node (lf 40134926082057) (lf 92368305782824) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 783720900679024684) (lf 62126769446953) (lf 62126769446953)) (node (lf 70925010329681) (lf 8707655926492527198244) (lf 70925010329681) (lf 70925010329681)) (lf 70927023743073)) (node (node (lf 10330573015638421438472) (lf 1026926277485690944) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11658630516849915559964) (lf 1008923971792142422) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 66527500755045) (lf 140753058660456) (lf 66527500755045) (lf 66527500755045)) (lf 3522841)) (node (node (lf 10625756967207516225564) (lf 138551552344176) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794187) (lf 5368922124) (lf 1794187) (lf 1794187)) (lf 1648386740367253550) (lf 3440993)) (node (node (lf 15637815465) (lf 12885819456) (lf 15637815465) (lf 15637815465)) (node (lf 123709622509721) (lf 9932324884) (lf 123709622509721) (lf 123709622509721)) (lf 113643749955258445950943320) (lf 16644137080))) (node (node (node (lf 1171471) (lf 954858787842981934) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 1008901981559586862) (lf 417827) (lf 417827)) (node (lf 123710025179297) (lf 129753781469226) (lf 123710025179297) (lf 123710025179297)) (lf 141304359002361)) (node (node (lf 1270046982769172498) (lf 109960491827272) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4362477601) (lf 792708304429219848) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642281) (lf 1071978764487606352) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)) (node (node (lf 1008911880453062808) (lf 116558702215196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14430134419) (lf 999892582073188364) (lf 14430134419) (lf 14430134419)) (lf 70926084202577) (lf 3441009)) (node (node (lf 26941055131685) (lf 139653010145376) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967087323) (lf 9932767252) (lf 14967087323) (lf 14967087323)) (lf 8523833403) (lf 1008889888743620632)))) (node (node (node (node (lf 1335431) (lf 1008913529384468508) (lf 1335431) (lf 1335431)) (node (lf 96768634470564) (lf 7379508363183486566428) (lf 96768634470564) (lf 96768634470564)) (node (lf 1135030266232520860) (lf 96762392346650) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664527069)) (node (node (lf 83418980732527781374738436) (lf 1116991672963498036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 864793390553235514) (lf 1531963) (lf 1531963)) (node (lf 13134568226422340206628) (lf 8191345257408394657840) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3514795)) (node (node (lf 6241361941) (lf 117660831318102) (lf 6241361941) (lf 6241361941)) (node (lf 1035945575462789314) (lf 108860778528776) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726115) (lf 3522871)) (node (node (lf 125905424130181) (lf 98967589650476) (lf 125905424130181) (lf 125905424130181)) (node (lf 103367511432038939215151126) (lf 120952453726220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056419) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 1116979578335592478) (lf 11074084997) (lf 11074084997)) (node (lf 130853696299178) (lf 1144000075715706908) (lf 130853696299178) (lf 130853696299178)) (node (lf 140202833862815) (lf 8560081971703559094304) (lf 140202833862815) (lf 140202833862815)) (lf 140754603163886)) (node (node (lf 5838725143) (lf 1116999922454822970) (lf 5838725143) (lf 5838725143)) (node (lf 3959791645) (lf 9372062987713613070400) (lf 3959791645) (lf 3959791645)) (node (lf 108203214782563847118798886) (lf 15838576720) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 10738720910) (lf 1117018061242564708) (lf 10738720910) (lf 10738720910)) (node (lf 128107668906183) (lf 9529573388) (lf 128107668906183) (lf 128107668906183)) (lf 138554371817700) (lf 3260753)) (node (node (lf 57727112224777) (lf 105565196386356) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882073) (lf 93468018163726) (lf 66526426882073) (lf 66526426882073)) (lf 16712114389) (lf 13422911560))) (node (node (node (lf 79791760605869319544422404) (lf 1144006673658003496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11216124835161333661736) (lf 8486313016404165951532) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 70925010313297) (lf 127554355527716) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590881)) (node (node (lf 10268876937) (lf 105562445316160) (lf 10268876937) (lf 10268876937)) (node (lf 11658900736126092673052) (lf 1035953266137808996) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 62129454243913) (lf 990900775847329862) (lf 62129454243913) (lf 62129454243913)) (lf 3277083)) (node (node (lf 106113677910173) (lf 1144050654123114616) (lf 106113677910173) (lf 106113677910173)) (node (lf 893009) (lf 127550328356876) (lf 893009) (lf 893009)) (lf 140203773452463) (lf 3391845)) (node (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (node (lf 123709622493337) (lf 720657309608706068) (lf 123709622493337) (lf 123709622493337)) (lf 13872528070710259417176) (lf 17046790270))) (node (node (node (lf 1215997190170861574) (lf 107214061568046) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12148056213) (lf 7379535397975390371892) (lf 12148056213) (lf 12148056213)) (node (lf 141302345474209) (lf 999892582073499690) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969537)) (node (node (lf 2214830107) (lf 1144024265844047944) (lf 2214830107) (lf 2214830107)) (node (lf 11806492703664705503264) (lf 5460875831733246869512) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 108807751488355205487591464) (lf 1071986461069115472) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162411)) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 102762974726248130400632852) (lf 1044931877552914444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926084186193) (lf 3375481)) (node (node (lf 24741897609229) (lf 136354877866086) (lf 24741897609229) (lf 24741897609229)) (node (lf 16846151899) (lf 129752305074196) (lf 16846151899) (lf 16846151899)) (lf 16980598971) (lf 107212585173016))))) (node (node (node (node (node (lf 155655) (lf 756690508633669660) (lf 155655) (lf 155655)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (node (lf 123709890978005) (lf 999880487445594132) (lf 123709890978005) (lf 123709890978005)) (lf 16846119099)) (node (node (lf 1204243) (lf 878307492533633076) (lf 1204243) (lf 1204243)) (node (lf 1581237) (lf 7822284277342989189172) (lf 1581237) (lf 1581237)) (node (lf 1153045214430691488) (lf 11811815472) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 1157564759124410592)) (node (node (lf 1946378253) (lf 1035944471856726100) (lf 1946378253) (lf 1946378253)) (node (lf 140750441808032) (lf 8191020976244990836744) (lf 140750441808032) (lf 140750441808032)) (lf 136904835915945) (lf 3326251)) (node (node (lf 88255274414894044227608610) (lf 109961766567966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 134705007239381) (lf 14496235532) (lf 134705007239381) (lf 134705007239381)) (lf 62129454063665) (lf 3506553))) (node (node (node (lf 1335443) (lf 1135014318951071772) (lf 1335443) (lf 1335443)) (node (lf 61026184060971) (lf 9297996768450533867548) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332690001951) (lf 15570108442) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609204256988)) (node (node (lf 117108525670547) (lf 878307492936286266) (lf 117108525670547) (lf 117108525670547)) (node (lf 16778748074) (lf 9298167921729048674362) (lf 16778748074) (lf 16778748074)) (node (lf 134706081112293) (lf 13288210502) (lf 134706081112293) (lf 134706081112293)) (lf 3227913)) (node (node (lf 14765260957) (lf 123154631360608) (lf 14765260957) (lf 14765260957)) (node (lf 1646665) (lf 130851011411976) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 11543642156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 122609976631495) (lf 999917870841004044) (lf 122609976631495) (lf 122609976631495)) (lf 8389599349) (lf 11275427880))) (node (node (node (lf 4764852231) (lf 878307491728326696) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365801) (lf 8412616109902717845544) (lf 26941189365801) (lf 26941189365801)) (node (lf 1144037465621479582) (lf 999887084515360800) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023841401)) (node (node (lf 18143619751945) (lf 900827140743299136) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389140533) (lf 9150548940839411433544) (lf 8389140533) (lf 8389140533)) (node (lf 1071984270166999238) (lf 122060555403356) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3227925)) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 118760746303624) (lf 720657306387382284) (lf 118760746303624) (lf 118760746303624)) (lf 1957999) (lf 3408215)) (node (node (lf 11879653541) (lf 105565599039546) (lf 11879653541) (lf 11879653541)) (node (lf 66526426767385) (lf 122055320911886) (lf 66526426767385) (lf 66526426767385)) (lf 16443547829) (lf 14362894422))) (node (node (node (lf 900812293645844612) (lf 878307491996762156) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 9298023798844391161900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 70925010214945) (lf 1153011673150914596) (lf 70925010214945) (lf 70925010214945)) (lf 70926621089889)) (node (node (lf 14563942553) (lf 1135014321366990912) (lf 14563942553) (lf 14563942553)) (node (lf 4228341791) (lf 1135043453861691504) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642341) (lf 9445777909713082318918) (lf 66528037642341) (lf 66528037642341)) (lf 3244321)) (node (node (lf 123705863938201) (lf 92369446043676) (lf 123705863938201) (lf 123705863938201)) (node (lf 7584096337) (lf 792723697592205324) (lf 7584096337) (lf 7584096337)) (lf 62129856946281) (lf 3162479)) (node (node (lf 1342104577746755618) (lf 136352864600136) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 136904298930329) (lf 8560027921910960783380) (lf 136904298930329) (lf 136904298930329)) (lf 16712114393) (lf 878297595049787416)))) (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 8412471988117571960860) (lf 3020201997) (lf 3020201997)) (node (lf 139103053766813) (lf 8560280123490093989908) (lf 139103053766813) (lf 139103053766813)) (lf 8658067549)) (node (node (lf 14094074003) (lf 963869285632622644) (lf 14094074003) (lf 14094074003)) (node (lf 1581225) (lf 9298059832039456702516) (lf 1581225) (lf 1581225)) (node (lf 15772475619) (lf 129754184122416) (lf 15772475619) (lf 15772475619)) (lf 1157564758855778496)) (node (node (lf 2214830101) (lf 1117009268907638868) (lf 2214830101) (lf 2214830101)) (node (lf 1630279) (lf 87970057289736) (lf 1630279) (lf 1630279)) (lf 128108474212521) (lf 3260721)) (node (node (lf 88255274414894044227608580) (lf 109962437656616) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 990910679573217428) (lf 15838576652) (lf 990910679573217428) (lf 990910679573217428)) (lf 111225898279994892218925104) (lf 3416479))) (node (node (node (lf 872488965) (lf 954849991749959710) (lf 872488965) (lf 872488965)) (node (lf 61026049810447) (lf 8412616103305648078876) (lf 61026049810447) (lf 61026049810447)) (node (lf 1576312652513853470) (lf 120952453726234) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 115457138711704186634616894)) (node (node (lf 7822122132367603810436) (lf 954870335869190202) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362559541) (lf 9150593972437638709312) (lf 4362559541) (lf 4362559541)) (node (lf 1062977070778040484) (lf 127556637229126) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178765)) (node (node (lf 18144022454287) (lf 1135030260728823904) (lf 18144022454287) (lf 18144022454287)) (node (lf 57730333745223) (lf 972852292208951304) (lf 57730333745223) (lf 57730333745223)) (lf 68727060930661) (lf 3227975)) (node (node (lf 3154452519) (lf 105564793733166) (lf 3154452519) (lf 3154452519)) (node (lf 122060287959238) (lf 1044957166320730124) (lf 122060287959238) (lf 122060287959238)) (lf 8389566565) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 963862688562855976) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 9150611973642008690728) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690018385) (lf 765702101975515172) (lf 53332690018385) (lf 53332690018385)) (lf 70927023808625)) (node (node (lf 10330573015638421454868) (lf 963877535526600768) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8389042221) (lf 9150611991234194735176) (lf 8389042221) (lf 8389042221)) (node (lf 130857387704518) (lf 130856782774366) (lf 130857387704518) (lf 130857387704518)) (lf 3375385)) (node (node (lf 53330676293657) (lf 136348770959472) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794243) (lf 87963077918732) (lf 1794243) (lf 1794243)) (lf 69826438291503) (lf 3293535)) (node (node (lf 15637749925) (lf 138550948364346) (lf 15637749925) (lf 15637749925)) (node (lf 119311441764505) (lf 999877188910710798) (lf 119311441764505) (lf 119311441764505)) (lf 974935) (lf 15436636262))) (node (node (node (lf 1171595) (lf 1116999921515298860) (lf 1171595) (lf 1171595)) (node (lf 105564995944616) (lf 8486313017503677579310) (lf 105564995944616) (lf 105564995944616)) (node (lf 141302345490653) (lf 11409162282) (lf 141302345490653) (lf 141302345490653)) (lf 116061638510497148659695712)) (node (node (lf 1270031589472165906) (lf 1008916277022687304) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8523341855) (lf 974860) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738601) (lf 1071977664975962192) (lf 66527500738601) (lf 66527500738601)) (lf 3195173)) (node (node (lf 8265006124671624773784) (lf 102265050841116) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14430150867) (lf 792726996127137804) (lf 14430150867) (lf 14430150867)) (lf 70926084202601) (lf 3285391)) (node (node (lf 8633913990596238000266) (lf 15033303136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9150562459341049888920) (lf 792714903646765076) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1153058410180968664) (lf 878307490654584856)))) (node (node (node (node (lf 1597573) (lf 900827138327379996) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 7084324429206577840156) (lf 130304007577771) (lf 130304007577771)) (node (lf 139103053717661) (lf 990879885126008858) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719085)) (node (node (lf 46732801155093) (lf 1035926879670681652) (lf 46732801155093) (lf 46732801155093)) (node (lf 2039977) (lf 1035926877858742324) (lf 2039977) (lf 2039977)) (node (lf 59930430971941) (lf 999895880608383024) (lf 59930430971941) (lf 59930430971941)) (lf 3227907)) (node (node (lf 6241394717) (lf 1008923973604081750) (lf 6241394717) (lf 6241394717)) (node (lf 1468229558448218118) (lf 93467615510536) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1049465172316979368) (lf 3391797)) (node (node (lf 95119098552453) (lf 138549740404776) (lf 95119098552453) (lf 95119098552453)) (node (lf 1761367) (lf 990900775847247884) (lf 1761367) (lf 1761367)) (lf 2056437) (lf 3178881))) (node (node (node (lf 2483134469) (lf 1035914785042776094) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 9371954881531346681884) (lf 131403519221903) (lf 131403519221903)) (node (lf 140202833862875) (lf 1153042459476590618) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 7822230220957885309060) (lf 102263910432826) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857197) (lf 1135012667536048192) (lf 3959857197) (lf 3959857197)) (node (lf 1892455) (lf 14764703824) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 52231030448159) (lf 1035953271707844708) (lf 52231030448159) (lf 52231030448159)) (node (lf 48933703852041) (lf 9445777875628221857800) (lf 48933703852041) (lf 48933703852041)) (lf 130307900350637) (lf 3178833)) (node (node (lf 57727112241161) (lf 126455514972206) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106603545) (lf 87970459942926) (lf 48934106603545) (lf 48934106603545)) (lf 7852433461) (lf 13087752250))) (node (node (node (lf 9740061028098481635332) (lf 107213658914856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11215908654132681343016) (lf 6862999537914772619308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332689952801) (lf 11006509092) (lf 53332689952801) (lf 53332689952801)) (lf 70927023743041)) (node (node (lf 88520954912905) (lf 1026927930309902400) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126495391772) (lf 1135030259722092640) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 57731273498697) (lf 130857722298476) (lf 57731273498697) (lf 57731273498697)) (lf 3162395)) (node (node (lf 10625756967207516225560) (lf 139647305891952) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925259) (lf 118753161592844) (lf 1925259) (lf 1925259)) (lf 13503584177088541540398) (lf 3490145)) (node (node (lf 128104984289417) (lf 136352327729216) (lf 128104984289417) (lf 128104984289417)) (node (lf 136903762043081) (lf 81369229377556) (lf 136903762043081) (lf 136903762043081)) (lf 13872528070710259515496) (lf 16644595832))) (node (node (node (lf 148436083138566) (lf 954870335063883822) (lf 148436083138566) (lf 148436083138566)) (node (lf 1482805) (lf 1116988373153480750) (lf 1482805) (lf 1482805)) (node (lf 141302345490593) (lf 130853293113386) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002337)) (node (node (lf 1286173) (lf 109964249923656) (lf 1286173) (lf 1286173)) (node (lf 8657575985) (lf 9126903816) (lf 8657575985) (lf 8657575985)) (node (lf 62129453998121) (lf 1062977062656868432) (lf 62129453998121) (lf 62129453998121)) (lf 3375401)) (node (node (lf 1335331) (lf 117658213859356) (lf 1335331) (lf 1335331)) (node (lf 8043744303020015894674) (lf 1153014971685486604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926084202545) (lf 3457393)) (node (node (lf 3288703019) (lf 15301738596) (lf 3288703019) (lf 3288703019)) (node (lf 14832853203) (lf 118757188632596) (lf 14832853203) (lf 14832853203)) (lf 17114833147) (lf 1008913529116033048)))) (node (node (node (node (lf 1597575) (lf 85771236016156) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 9297969746852769595420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1135028616763703452) (lf 13288128538) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345131228)) (node (node (lf 83418980840616371656237074) (lf 1116999922052169780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4228341803) (lf 9298023806540972556346) (lf 4228341803) (lf 4228341803)) (node (lf 13134604257418583777316) (lf 8560280138883256778800) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3547567)) (node (node (lf 6241361933) (lf 1117010364661170262) (lf 6241361933) (lf 6241361933)) (node (lf 963880284776317062) (lf 9127460872) (lf 963880284776317062) (lf 963880284776317062)) (lf 16846266603) (lf 3178813)) (node (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 103367511405016791359471638) (lf 122052099571724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056403) (lf 10470121500))) (node (node (node (lf 11074183301) (lf 810740301231980584) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082866318) (lf 9298275991627431346204) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610245099679) (lf 10738073632) (lf 122610245099679) (lf 122610245099679)) (lf 140754603163870)) (node (node (lf 84023517438318590189256710) (lf 1135014320964337722) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389091373) (lf 9372081002112122585152) (lf 8389091373) (lf 8389091373)) (node (lf 131407277777123) (lf 15972810832) (lf 131407277777123) (lf 131407277777123)) (lf 3260687)) (node (node (lf 122056529404046) (lf 1117018065000661092) (lf 122056529404046) (lf 122056529404046)) (node (lf 119310502125705) (lf 78070694395916) (lf 119310502125705) (lf 119310502125705)) (lf 130307833233580) (lf 3293521)) (node (node (lf 57727649128457) (lf 109963242962996) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769429) (lf 765690007347609614) (lf 66526963769429) (lf 66526963769429)) (lf 16980549861) (lf 13423370312))) (node (node (node (lf 9740205152083657170950) (lf 1144021519011135528) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524526761) (lf 9297969755648862617644) (lf 97318524526761) (lf 97318524526761)) (node (lf 70925010313249) (lf 129753378816036) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 119307280490633) (lf 107215269527616) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592315) (lf 9150621013826612281444) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243881) (lf 1044943972181082182) (lf 62129454243881) (lf 62129454243881)) (lf 3293467)) (node (node (lf 123705863954589) (lf 1144050657881211000) (lf 123705863954589) (lf 123705863954589)) (node (lf 663565) (lf 140746078502924) (lf 663565) (lf 663565)) (lf 139654017663206) (lf 3539301)) (node (node (lf 32438747504683) (lf 123158724870216) (lf 32438747504683) (lf 32438747504683)) (node (lf 136903762026697) (lf 8117288049742616723476) (lf 136903762026697) (lf 136903762026697)) (lf 141303956283625) (lf 17047249022))) (node (node (node (lf 86871016292486) (lf 1116999921649516590) (lf 86871016292486) (lf 86871016292486)) (node (lf 134152566636692) (lf 8264979113515059462196) (lf 134152566636692) (lf 134152566636692)) (node (lf 141302345441441) (lf 1044928579018293290) (lf 141302345441441) (lf 141302345441441)) (lf 141304358772929)) (node (node (lf 51129505521691) (lf 1144024269602144328) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953460897) (lf 666607513386516488) (lf 12953460897) (lf 12953460897)) (node (lf 136904835916005) (lf 1153052355081388112) (lf 136904835916005) (lf 136904835916005)) (lf 3195179)) (node (node (lf 15235113123) (lf 10469900316) (lf 15235113123) (lf 15235113123)) (node (lf 12544308436063486623764) (lf 1062946276330831884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 70926084186161) (lf 3408249)) (node (node (lf 59926403964965) (lf 16643981424) (lf 59926403964965) (lf 59926403964965)) (node (lf 1126021967399051474) (lf 130851816718356) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 17114816747) (lf 1116976279800709144))))))
set_option maxRecDepth 524288 in
private def p24017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac0a788c911a21fb42db809701761c5c45287f311d20a8c2fb863f08461114686813d0e8a051c35086cf019d0a8e46485b711a20d54038841911ca100c6078bd917d60a8c0db47f38b9e0e5c1aa8629084a0ba422181b718211c5e03882ad0bfa180c472864b11d1053e1cb802500420d541bb87f5029e1c5c2ce82af116617f46b2892f0c9a24ca38bc071055a0abc459414f872e01c40a7866d0cb21c5c3f982ad1212053c05d85cf012e033c45b86cf0c7e1a8421187451a191fce05d85cf0b3a1fcc265836d012e0c3c067839f0ff3358436747f38ff217dc4894717804a0064192805106910fae1eb8397004a0b8c1ef83e305320a4c3d38aff00320ecc1f583250e2e1fd413885cf00e202ec3f98903100620cc3fc865901a6244c36785f70d420ab438d88ad05be0a123f9c0bb0b9e01c41b685b7012e034436786d10d421a6c3a287431a1a0df4157844d054a22ca38bc5cf119223443f6836d0b6e025c05d80d10d9e1b44350869b0e8a1d0c686844d06f90fae17183df07c60a642f382930f4e09dc13883d715fe008c00883b307d606a438b88c90fda23542db80970176060c068827b105e1b4238bc021002209dc05987f501761c5c4818927124a025c275818317cd1c5e138814f0cda034c48489390da216dc04b81830d361c5c13d43eb8046004424584b1095a068c29d8d6f12a635a446e42e385320a4c1eb83970f4e2bfc0128019002201a418f82e307b60fac43a8055111e015400c8025063e1fca458c48b09951fce3f984f716491fce13b80230022250c265848b035224e40c187f2911f13941888b2c90eb2314477866d11e90fae3fa87ec85c70f5c1cb801900220a6403482930f4e09dc57f802101660fac171879a905f1e3c38b471580de04f423a814485c700941cb8019063e09c42e783b301761c5447688c900aa200c41980d30d9e1a8438d828505ca0b7c1718913115a20bc21e88378c0618fa419c06f028e053409e882e900706c40d7890710ea13342ae89090cae244a38ac09716061ef20dbc271037a06dc38a827a8ec31e4c3b047f99222199446447f389e22c521ebc29307ae0f341ed88cd122e19b448d43d78fe60a4c1eb890111920f4c481866d12111fce1468293110a223c1e988910fd719b444c43d785260f5c46682af106d0f5e57f87a70fe6025c0108011051a0a64059829300320f5c03487eb118a015458484f711b91fae008801905320f5c03483d315fe1e9c3f587f3012e008414680b300de0094458859d09961d940a288030cda19943fc85f712a5200e4778afd10651fe63328659116e17f44b047eb8fd60084008828d053202cc0378803028a1fe2458c071055a0f4c45888b71266195c49348b78cb20abc46048b180e20ab4008801905320f5c03483d3051a179c3d380230c7e0e842d1848b03522c4433682af116d1fce14c82930fda1fcc1e987f58fea19b43fd47eb80420044146829901660a4c0388d7d055e1fac41bc07111620ab430185fd1246193449047f9803200443fc8919106e025c1eb806911e62bf602a8afc90070084008828d053202cc00c88030ff2246404b83d700d223cc581c0551605200e0108011051a0a64059829300e235f41578d7f0fd70f4c6bd87eb1aaa200a6bdc0971af535fe1aa807100de22c415686030886112423a813c9af70a64038801900220f5c1e980691af623bc4548659055a180c47e4d7d85320a4c00c8011119a1fb41eb809700d223146bdc05509ca2c223bbc7790eed045608a8bd29af305a46bbc415024d2d1e3e0879b004200443cf80af168e025423a816315fa1e8a583c5f70b452bfe2f687d4913b170c157889c95fb01bc57e8b0702722bfa6bac5f70c7d35ce1a180e500d12c463fa8925112223bc0c18b109ae316fc6b64d6f9ade19b433088e49adf2344331892e9adb17dc3114d6b91c219b44954b47812a2bc2580cbd3022a2d1207fc109168e03fc5a64109821203ec5ef4af195fe2c0407d8af09ad319944934d678d3a1b4a6b2c6030b45200e3fa88030cca1fb26b1c0df00d135863c987449abf17dc31e4b1180aa2c426aec5211aad356e23d80db1ab304840ba4d5780e205ec0f546c98ede1b22313c36f0721189631385970c4935562fe82aa9aa70dbc1d544b589221322257c4af0b3212d2573cab515ce19345744d518cfe18fa3b2c3a5063d1a6634c876486430c241904395851e0a540b9438f871e166c1ca4d4f8b2e167c1c6408180de02026a6c48b0991352e2dd85ee9a931ac43c6870a9a8f0ccc6934d458f161bf237fc2350ac11a5634a86ff03c5350e0978d41808e01da69fc033037a016a69ec6990e0934ee28d83588deb1d4437a4d3987f6168a69bc61d0b4534d628d853e9a67343c0f14d318f1a1bfa697c04300f134b60238d2b845601e2694c0791a1f343c37f4d27808a016a692c22703c51cae3c5872a9a471bbc3c686a48e2b0a1438a8d218f261c6a68fc6fd0f161aba68ec04700f1346e0e880669a1717dc6854d19843614fa68bc6af1a2b1e2c35c4d138f161b5a688c6d91a1f1e3435d47598d661bc63bd86f08eaf1d643ab4d0d86da0e72685c43d0cee18fa684c603055106760c9819d0059341e2ae84ce9a0b134c26b8ad08937134c244849a9a07122425e419786ae0d440c8c191032e00b22eac5c90ba9) (q (ReplayFast.packedGroup 6 0x11b423a87e30fd10f461ec83e51ada11ec20a87e0824b0534049866907a217dc14b812507b20f9431f846d08ea1f8c1eb4125824a0a5c2fb83eb08ea18fa1f5c3eb11f2224445d85f7004a006444a883d080a1d9431f4405916224f42748d771046052c0758c1887d735d423a8439087a0064190806f11f2251c48f883d09ba0c446228c2d025e2f32092c5f706aa009401081250b7e14346ba846d08ea10e430f84a10b460ddc1c183d78152164a092c5f707d60f8c1ec83e5121a1ffc6ba846d08ea0f5c3f181250b86101440643eb86ae0d54012802300420f542838891117622741f54593824a208a1f5c5f70c7e0f5e236862287ab17dc24985130b720f6c1e983770b450f4632b866901260a5c4ae439d84c608ea1bfc3a508890df61c085a285df036c05641b7803200440a7c0e500c90536049829701260a3c0a6892707d6253a0a6cd6b029a199c468414d8cd219ac493413f8b9216ac68685db11661d12082c1c1050a348437b40ff817a3432049c0930fd5035608e8b588153035407f40938126053c08281670246059c037814d027e0f541f283dd0766024405480df036e16ac2d6888c836f17240db884b1092213c414836d017a0bbc34d87470efe34341cf85db06662c2c0988b0e85df1d0c1be8401024d06de0db8127080210542e482ef06da0df43a1869b0efe201c2ed42ef9242196c48d41b7824e1054456414d82ce11b409341118d3e1c62082c10501260f541f283dd0222053a0a4c5f70c7504461d987c50f4e1ef43e0836d0b56172427c85db0efe1a6c3a1837e820b024c3cf810501aa11b40888149021a304a0a4c06f027e2d3c5ad8b39026a1e8a088c0f902022d82082c02507ca0f5400c831f08f603940888105184604045c44105820a046c5a98b55065a1ef2088c11115f2041457941118236040458640d5812204441eb4093829a024c3ee40d38fea0342049c14f0126191c3ec40938f361fac3f88d79029a053c2e483b301a60a1c06a814702c61ec42d687a70f3e1f743d1809305de02e40db80cf0fea176a06ac7f101aa0a1c3f58d7900de1e7c0a4846d027e1ec404986cf0f4505263f587f11af21e7c06a82870292223c40641498fe2035414380d30fd635e41ec883300aa2224447881481ab034c3f8814d0fd6053c010801101aa05a405783d9103601543d340d581a605343f5814f004200446bb80af07b220cc02a881a81a71fc43f5802100220ecc1ce80d51aee034c14380ac81a71fac3f883b3073a03546bb806f050e034c06880b9029204f4402414980de006400880ff15e211b4034813f07a220c2069c7eb0fe20ecc1ce80d51aee1c540694111821a03e40888b5881a70ecc3cf8093105602e40a480d281ab051c0b4816301aa034c05c8287100a024c415439d829e1fc40a687eb0b92006400883b30da21b4c34d869d0e861e1c1ce83790b56176c3fd859302d2018c5a3459386f200840088d77015e0a1c2c947fb8c9e13d442e45938b560ecc42a85931132201c200809707a20df41b6891a8d9f052445b459386f22034447881e873b1fc43f587fb073a35dc0108019002202bc40c8287111a024c0318af0873b1fec41986d30d3a1e1c0a787f1029a1fac2e483b3073a193c27a85db0b5a0a1c450439d92ae0f241ec83b30da61a743c386cf0d421d142e4806f100e246c2ed80bb0b260e74211842b027e20e2419c14d029e217432788548ff71e9c3f587f102c605340a787fb1226193c48447fb8da61a743c386cf0d421d142e483b307b20f2441888070bb6164c419895712361fec41c48338c9e1f7240dc8fd0c9e23d2403c4f509f223d23fdc42b07391fc63dc814d029e194c3ee47e38042004409380ae8fc3008400880af00de04fc40888c90fda1f8c416414d8fd6053c0108011110a17dc3f0847b08da105420888951aa202bc460814d102223243f687e382921f8a0a6c021002202bc33487fb103e24240a687e3812a22da3f0c14f0fd622146ba847511ba1f843f188451066049c1438807111e20fa3f0c14f0fd622146ba8475087a108c21c88dd0fa21f8446087ed10661fa6092881102920f5c07f47e189ea17dc3f0883110351f862fb8833024e188c14387e10b821fa407f80990fe1206e43a83b30bee172441981270c460a1c2d285db0efa1a843a2880d111e2064686881a901b223444b880c91bb19a43e848c1905a19a441c48b780de2ec45f0813917a51c6e14285db0e3622ce3c9877c8ef317243bc48ad9222196c4844897812a03fa44ac06f087a04fa448c071055b180c156488f812603fa442c885029d20c605d80b9106122163ec865b0fa121d62e086228f031e0c3c04833804200442fb86230b82170c05948038b7e188a3facd670f0d1fae3f5814e8fe701c415247eb8fd61f223bcc1c30bb61bee37d87790f091fae33387d087d719ac46e43d787ae046c0828b4e81ff03fc1f54405824a208c04c840507d51c5e2e18622880b101449583e50ffe025407fc0ff16010fae07f8bd887af2d945ef8101182d0b8e2088622829f1f5457f814f07ae1e9c171828d11220a4c3f5888485c70a341cb8025003200441f383e300d20c7c3f4888900aa223c44b88b1112a13c459242a3812e2f8a0a7c7a704ee0f5c2e7839715fe0d54037802100220ecc14985e705320b8c1f183df0166) (ReplayFast.packedGroup 6 0x305628e85a29823171c13f4c0f811604042d24beb8c3615025f3c317044612dc2b04be185e209725efc1fd11a12f4e1cc831491a305e44684bcd86b2107428f8d36976322342d1851f06b12d960378b2d8a3612a45964b5b87460dda3ccc51b0f312d6647086b900ad2d3e0be84c109252d1e0ed898e9673009c0d340b7862e101468e40b1816e004c0584b2d8f1a2c0258ac521042e07aa588c0e702e92c3e29a8358961b08dc0ea8b0985fe09b2581c2390edd2c0629e884b8c3a1854446884b0b45240e080890295ff146c68c4afd827201da365cd3d0d9527761cc89dc95f3002418b4af383a6018a578c6170b45258630d853c92bb00dc0bc80731a3e3492491c21b1245243611289390d761ac4698890d00e5255e357807292a7190c346494f8c1614f24a3c02f1266250e68b8072927b180c32143d7894e0f5a49cc2251a3924ce1178d2e925f013c495c23301012496119876e92470724490c2ff04dd247e254853e923705ec0f74919885e1d34398491782fe168a489c72b0d4524460e88062921b00140f149098c6e110a42ec47f10b9181e30382a8920f345403b4903811603ba480c41d083e11ec1c8407d9a6601f247ec17903c523e614e81ee91e707ac0f68177053a1a5c36d80f291db12540c448e98d461cac18a48e581ca01aa470c0431a551e360be878c91bb11fc1f848d9860a05ca46ac1d704d9234611781e2919b12dc1cb83189193013c1118084918b022c07948c189720c5a45dc3171123154c3b88732907300f40e480629037035c41c4799898615823c7c04300ed1e3625184bf09251e2e02780848ef704e42d2800700ed1d9e26183208ebb013c03f472980861abc68a8078827f0ed409f47058686224237bc0710ded18be01d87048213040408445d98b9a340a25ec5cd097917262e485d88bbb17242ee45d78b92175a2edc5c90bb50e7e2e7839e8b97172c31746318b9618c2316c5cb0c5909ee26a8d0484e309c413d472580e2206a36ac7290da91c1e39287068dc31c9437046c38e4a1b0a006c78d00191bbe3c686ee8ea31e3c3ae47498ea21e62391c7510e4502fe3bd80be8d2f1dec34b472f8ef61cba366c78b0ecd1a4e3c58748817f1b3405f400d8d26003234bc69700191b4617686d0916f0dd41d548b389fe22c20f7c07103dd0c961848324863b0c2418e408580de02120f6c07103d907c603881f083d701c40f5437786160dda191c30906450c7e184831e89270c34249408380de020a03fc06f00fd1fc603887f081d7191407540938c8a024a456c3cf1aa51dbe10c8d5c8edb1db43a6c76f0e99229610a8d56911b0fe444647718ea21dc2450c62b0aa91c561fa84710e29227611b8560912b035c44a80ae8f2301c43c84105820a1d0a44cc3f508e2111244bc0310196016244ac01b00c51ab639286ac91230394036c1d700d701ac007806c911f01c4293823503d521260228742835b011442441a5835a00540d2488d87ee168a42acd0910aa0a92444c12712d1221644286c582261b12442cb63020e305238ecd3d0dbd0a1614287290e3921762f483f28db31e3436c4855847220a2427c02701651fc629487f08bbf177c34846b18f1a1ac2425c30b06b12126066833100b120ae017882a908b180431f483f9a92097241ec04b107300ec0314833819a016208bc833022603f408b8b58906720cc08f810b169d20ce5b28107182d20c64ed89d30ca2275a3c1c2f504b51d8e3c187628e271c94389482d86de168a415c1bf1a8d20a62938562904700740d146c581fa2d52030c78d0d89017e030800100bd1b1e3bd86c68eab1e043aa481b861a14a41ac480d8a5614a42d146d78dae1e2c37148058bd21a1a3ffc04b01011a861fa86a08dd71c9437547fb85ea05523f8c17f03e11fb631b85628fd70d643f4c30d0b451f8e29383588fc305ec0d147218f1a1c823eec0d700c91f1600e80808dd31dbc37446fd8dfa1e2c38447c187ea111a3cdc3f50c6e1e6a3d1c3f50f3711bc223479380de012c03f47918a4e07c23a3c7110e7d17962f285a28e8b09dc0d44743805e016a36ec76f0db91c665b08463170d1c463a887108e2b04ec222470583b2037403446f78a420d62369c5fd0c411b462f985cb0c92153431646cf80b21ae635c878b0d451a9e03781448d4311c420e469f8ef61a9a34ec8b30f211a6e3c987908b4b04e4077459382d20c1a288c7510e0a0792224cd130d5d10ae023831700ee1016397877b0d790fae06f806487ab04e460942e3860e1ee2075c0eb0fa10536010801101b602ba092c5c1072503ae049828f01d503fe5ed8b4901f62f52075c125029a024c1ab8025003203ac07f882d1a1623a432788e10a22141c1e988c5063e23642af88cd0622152465840ff81d604940a6809306ae0d5401280230042006409680ff11c2144428383d30a1a231418f88d9119a0f5418888e9089210ac65640ff81d604940a6864f11d217dc07f85c105c503fe26883b3119203fc46680bd1aea108c09f43d78942168a07fc5f7087218fa075c125029a024c1d9829711c2172432788e90bee342c41680eb0b4a17042df88c911aa139c2ed877d0d421d1407f863e87a302cc04b8bfa81ff108c21c80ff119903ae685882d1122229414b88e107a223142798d6d082a20440758c2687a30f641f287ed07a2))) (q (ReplayFast.packedGroup 6 0x169c27a85d68b5b16b42e44e958392069a749c5b90bdd3a46254853c9ad335140f245f59ad223422e5c5f50b953a3e1af8cb48eb31d640c2490d83f22432746c7cb0f9200b26a4c25b1a9201ca1f5c03b07d53a2e6968047080a2302744c6c30ea53a1e03d8dab04b51e0e10387829d0b05e46924627879a189a741c1b90412097273fc0cb1cfd3a060bc81e69c8f081c7234e7f8676017a73ec8e1045639e273dc2251a1a39e66d582589cef12e411388908d2b05e412c86950e1510c602784309ccb399403c4e75874a36da739c04d00cd39c615081e69cdf011c4604e6d846e3762735c0df00d539a663a8201171d399e31589ea9ccb1b043b88554896b007425a83209cc70ccc25c83171cc31ccc3b885509a3300cc68c489191220c5a72fc5531cbb1c1c3b94e5b809a0c8272cc48b098d395e2e989e69cab244c02e4d47808a0ccc6a389131181394e36f8d3d03cd39460e4826e9c9f12ac25285a288631cfc39b87710d2610c4216812d072e02141928223096e155a173c22f0d9d0a1613982e7050939362c3836a9c9712ac252888c9237086448d4e498a363754422835897cf011c68a872b17ce01e2723c2f504b936666f580471b321cd24dbc11300e526c64d889b909ba26da18bc045062d39161e483aa9c8712a42a24e4182761d7271fc1c704dd36d61fa846f1b6938f61fa86f691bb17a446e4e3b8f12176a71cc279151538de230836a9c6b009c00a80b2909f00fc42781aa9c67380465e4db99b720daa718c58906d538be027831e9c5701145e943b5930225d41da8976801f003c6b64e0d807e02cc01381a896ff0ac44de4a6792ca25b404b89748f1f04e43c74a63823229861078072942b10f432042c99386275415789cc857b0b2416682bd14f5284e50a8a5914260abc50b4a59942a0acc15c8a5894af086c6eb49078086241c02d4a15942a295c1628a608c3338345bf45df8c32177a52fce2b14ce297c1578a629c5738ac53082bb14b138ae15a82c714ad382e19b8331194d32a665487f1865a32d20b8ce0b0c321fc4207830302e11fc61fa86070fe208e40a24e0b9c56382c14886909c5b08840f746cf80861b3c03c4e2b8532382a710ce21171d38a609c8e128ef7344c68a877a8e7b1b7439e4e27837609e40c74e2589422232711ccb114a21aec00186b100e5384e01a8e129c430d745c24e0b8f22382c70fc30302e538760bf888c9c370a343484e1986be32e270bc36510ab0d7c65e47918472020400e88550f21385626283249c27240c0808e118dba1ad40394e0f84263836106820f18a92db61038b6c9c170fd40a24e0986be32ea703c35f170538166ff8e0386ba38061af8b8e948f125c5234dff997a37f61b28b849bf737ec58f8333194d37ee195833916392a8e16882b91545293665c81391789292e5268a4a9bf316b42eb47758f021dd26fbccbb1beb0d7c5c64cdb86be3082595c04300b52ca601f80ac95a32b44594832f06662cba594cad119b60cec5944ad186560ce419a8b2a94a332c4527cd110b491fc63f8888c949b293452884f709d2293a528ca4d14a213c45704a4d89e613e42768a4c9497292c6fa8acd09de2b426fac4eb09ea2b3a525ca491496139c5234df387560ec418d83f29be30c1407281749bdf011c18b47e380e21f8a6f6c62b0861144628886de9bd70e6418ac04706292bce0718af29bd3088c0404de7808a0c5202ac05509f20f1c3bc45fb86de0f3c1d645f98bf217ec1ac4de5801e00740d54de3844e07926f0c341009a1d9a6efc2970d1d229629388a49bbb16b42ed4ddb828a376602780808be717cc3164dd78a3615026eac3f506b1374e2fe81ee9ba308540bd835307f2373e15481ee86ef0ddc60a4dcd88f236d2221c63d0885372e28d853c9b9304ec0b946f988f61be26e3c3f5088937161a9853e8df30c142f4861b0d21126e24d87510df1242623789089a2f00c468b4dc387020e1c60c4907920e1a8a60ac5450a7e17e460a4dc1843609ba3a2c61b08fa10741a9853c81431d140504dbf82f200326dec30504dd36ee36187409b731ab43a04db787ea110a6dac61b083136ce35b86af0dea1cac18b84df09a606226d8c179031136be397873a9b5b096403d8dab9a2a1c226d4c46f0839369e09a807a9b4b146c2b14da38012016a6d0c4950c16150a691cd23031123a619888e89b3f06d4134452b87fa14ac1ac4d9d867e01926cdc34300d536663618d529b2f08ac03d4765809a0c2419f87649b2b08bc68e4d938d761b640774d9186120cf43b24d8f811635ba301c6030c7936361178d2911a101f6117807c863b132418e4d8b808a00c419988c11226345a6c4c7710d81361e097878e9aff074c6bf4d85897e2c026c1c46d0831360613b81849aff037441e47eb8c2a30643f54d7d870a30626bdc04b107135e61fa846d083523a60d68045073223a26bbc3a706ed35be09880ee9adb00740d44d6b845e2f7c6b4cd0f00f5359e1848d3a9ac71ba435f4d618076358a6aec03d00c9355e0978076813b022c04e4d53826a01da6a8c3a106ed34de117807a9a6718741c5841e9a4305fc2494d19837a351a68bc0c700b1343611280789a0b1b2435a4911807a2442681c39918452b0e25c8ac2996304e403d4cad8bfa0aa2622c13b0f2530b623e841c984712e41894c198a3e) (q (ReplayFast.packedGroup 6 0x35ee1998045037a39544604b0b85422c2a57cc7f1163d1dae1af8b908ed3154c3b4876b1a621cbc57c81e292573e644958f971af62e3a7ccc35d170a3e5e1af892b1af63e561b28cbc9eef3ddc4814f938c5611441cc84329d9b085c7664f8386be329a6bfc35f06c633b2495cd7f12563e0c7c74f8586be2fd27c1cf8516d22dc40bc8b5103f6040c7c14f8586be315c637817903fa3e14610471d8e3a23127c8ce07194d3e3e5fa835f16913e361af8b689f1707ec5b84f898dc21d4a72fc36319b9340e1978d02989b2da427dc35f18ad084672f88fc840b0cac27d41ff83fe2da41028c4c83ff08440ff8b709bfb0d746fe4f878072043c13c809a9ca7040c150817903f6394a7c2c1191f070a84729ce5311893e0610782011899063613c818c9eff2f8c5a4803916d12f8e01b803517c5159e25c85670aa503b638e80ec9efb08cc58a4e0b861a0d447054f7b8ade22827bcc1231b5135ee10d8d7a9eef1c7447e4f75851601aa7b9c0e508fe23627abc30508fa05d25ecc107023e2f626bdc1c91eae35ea7b8c4790c361a327b7c3891b9916861d585a109913db61c2808d015d37be2698dee9d7b013475e4f6b85f211940aa437f87ea0dfa7b4c72f0e013b9e10d8ee680a70614003805301353b9e0e584a91dcd099e12182669ba70a5c1f94dcf9ba6373a7b3c53f1a6a09bc28e8293099e14527b2c5b90c453d8e079800b03cd39c60bc8e709d7f0fd40908ebe9ec30d4c20f4f5f8f1a14840bd829d0a82068c305827705ad0dde6e283769ebb0d0418f4f5b827237b27acc1351a813d5e148826e9cd70d0c7354f559a1e07927a9c6130d193cde1a18f369ea306f46d84829846a20a27a7c6291062194c32c89f09d63018c75880669e9b165c13f4f4b823e041c6174dc988ea039c17f8dc8802b007400a80649e9301341914529898214a27a3c01d10713d161e185da9e87009c00a80b49e83035c03642318b3e0e4203bc0430d5e1acc68a869f00ee01e411880589e7f0b1c4ce4f3d8d7a1cbc6f54e73868239ca6acc0d71ab10bae26186fe846302e4175823102093cee20c837d870e0df279cc0fb02623bea79bc5e90a313c1e2298f068143002c0bb80a09e6b0a846b44f3380963c62798c47b071210820b7c0db08f604840b7828701613c6e06d83891e353cbe0df8d469e5b08e40424f2b82fa133a794c46706d5346e01e8d1a9e4f17b41f8414f807a053a792c08d07193c8e1508de29e43157428a4f1f832a02c2550c2a115413c760ec80e300d513ee25c84fa9e3704840574f19807a038c7644ecf82623c6236bc0fd1d9e1b5c7814f1981fa0542601c0cd018e300a78bc02716513be60648ef88e1f1ba43874f158c82280a786c3831e193c4e1cb8de68c0b18141554f1181fa3b3e1508ece9e1f17a423c83ec9e1b02341fd4ec19d820d326d1cda303093c2e0be84929e130a840784eaf85ea3aba6d4c3f51b513c1617d862b0ce13b061d283248c1318e430448c991920552757c22703ee096a1cdc2a103c90bce06e8f0482af1444076413789723bba061c5711d5d02fe2c48ec0812b17a41f7408985e604dc0aa809502ad0126044804901860e6c05f4d6186863582783c3991de53c1613e8b289e0704c43fd4f0188c60daa77bc03d039a3bda464c12d11913bfe01381a28ff703f43fd47ff84721ffa45bc8b700593bf600580a29df70bec22c81549df3043c0ac4ef784fa068a77ac1f701fa0a846f1871d1d9d3bce098842e9de308f46ec4eef844e154a776c2fb04b93bae20e8421070e2232774c11302a9305e17c8154822b044c08c8bdc8213042408a810d0236305a08ac109022a2f62773c1a5050e09ba59cc01316713b96100820f189d3b8e18483490f7d3b861a985409dbf086c76c4edd879a3b6e1b7838c9db30bfc0ea826e9daf07541344ed58a42085c29f4ed3887a11041f64e4586de3912768c53d06a61062767c13101e13b36290823303d93b2e0bd8dce9d9307340314ec7889203ca761c04b0fb93ad61d185a2810704ec0414e97802e00ac0d14e278b2e1674258426b846e09a4147826a9c1714fc25885bf0a8124ae025892a94b300e471342bd857a29624aec1f912b9354610d8ec29a43196c74b4ca9805e26da48fce0b19511fc619887f082e311f40b8491b8436247a2ecc2191d69172e26985d885d30ba42e543fb87f635423c6c521123514a62948d208a47148c3c64a09940e276c32f8a089d8b080443145f5845e04d42fa4ec383ae00f425481a515fe069c0be8ec5003a3b0a762c341099e0a3428a4ec380d20a6428c427384e609d410081e69d830bec12d4e95807a3a52295c0710a553afe238841a9d7b0cfc6b04ebb865a0c5a6c1c3f51b053ae607181d300d53ade2298399085d1f7601d87dc9d6b00f40e8817b1d6712a40d3414f8096053a758c0e50689225601d88949d5f12e44fd4ead8192054a528c08b04562942378c6f10e01102620483589d57148429f4ea98086354a6c8c04f1b211c9639285a28fd30c2c3f44ea7825a01fa6c7c0f91b1d149e29381ec813b031c07c809c9d4b16f42f74d9f8446367a37fc5270dfd07ae29081ea9d470dbc1d44ea18666230274fc20900e501f60bc807c9d3b07a46aa455b8ab60d62452c235114917660d9854b0bb13a6e27a85dc9d3301c4037823a9d2f) (ReplayFast.packedGroup 6 0x26044bf831b12ce34845598e9b09ea260c4b683b30bae170c2d5897505160f1218dc981051225b42d68df909a213cc26d897312fa22c418d8977077a0a544b243c592ca0f141de897912ee104476d454d8b52139c2eb42ed8a9a193c17685d70d3a18c27e5c5ff0c7539ae0e88e6a9a7701bc69d4fc988fa186c2104da3882a1892386c0330e161c34377869f1b4507b629081ec831f00cc02b4187831e00140c34e719e221b7c69e8e709f8f31cc1508c269f8b2a4c1578ab09ea300cc7a8459d8b2e16726efcddf04d9141e28384ca8b3b16742594fc38a8e133a7e0c54b19a53efe09c89069cef15cc73b4fbb845e29d2688c28d07e5303e6078d110f1d36be6d7836a9d970e1c6c14d278a423b2a53dc2cf057e29ea541c2b105960b0c5414c5d806606e46934b11837206fc62e4abb88fe2c4225dc629157512d625a84ba82df0e240b7404982660122742c1f51d0928ee2528fba8b6f16dc51d4e5586be3952798c1211e613b762de8edc9f7b086c7214e2b866238aa6bdc0331af52b0e1cc832f15850f1e09c844f078d0fae19f83ea816f011c31b85630abe088c25b80b696230c0c5884d1b809a346a02dc0330372016a45bc4a1116d3eee0be8fb9898a3eba7d8c61b1dc230b2691c0331a462caa7b3cdcf0a853bb62b98f669c8b16147764aeb82f6373a21dc43b1c892b9e202831495772aec5738aeb1f612aee32786570c922aea575c6690ca6197c5754fb79706011c59e4e799cf201e26d5c2251b563432756c4531d59225e19880451c56244c44b4fb588b218ac32089f48edb1db42a845598ab209ca616c61b185936661948d989f67356c1438fa69b6f39941d286291b6d38ee713853c95b71c4412d40778d5e345447080768a2314440784abd805e01ca48cc04b0109124624884ca878f0e6448c8314850b02e41e382851c752ace27a8df89477025c1384a23841a083c6284a13947a28ec3288a32857b284c15e8a2314320ac450d4a2385860adc5114aaf95662af4557865715b52af632a866d15792ace33486670c9e2aca7d8c64713b13d3e7a789f49f5f147424943cd879a0f7c18f4fad8af234ac7d5cdbb06d535b601e8d6d00d110de21b8358931b186c6eb4375820e0834039408f86ea023a383c993131a093c4c546e18dc21c1c7b14fa9809e0c827d3c12101b60e240584fa58436072c25481a487230e4420c4f978a363752029c00900a53e5619c8d3e9ecf349411386fd8dfa09627a9c9e30a9227aa795c6430d0d1d1e3a3836a9b5736ac12b4f0f87b20e324dec9bd138e0aec4ec4ed782f2063601c818c9d7708dc730c51b0ac128b651682bb144538964b7896d055e25c2057c0af1c430a2c05a48e9982a18742a248b7894e2ec23f5c1cb043612a40d2828d0a31177e19b883289772c8419a8b24896b0ce419b8cc4891f013c184806f091d017e0de805e891f38bc25a88b6853f0e9c260829e85b30a8463742d78bd61a4214fc30108de177c2d186351ea509ce24784c880b309cc02c8fa284e7016461f40c592562bda02cc0c506be24ac02c8af6845b129c71240c580b224ac58f4059818a23a40378e0300b20d7c1968b8d0ae2282c397835b0e762e241b5846308ae2e1c3f58b8a80b303144748e0306be01640f2c35b1711016602c8ed716e1016619681e516d200cc0fd8059170e118c0d686a50d461a7c698872b0e7623f475d854b06d501660fd8033065a01141c48b5105423a043808d3d0d3e1cbc39f80591bce3e8406083971e1e2e4a0f2c21b1c86072c254860b0c3606945c9827716a20be47d082a101fa0b5c39c410586ba2e3a062c0c5020a37fa0d3c4b9141615bc3158e60820b0b644928c6e818b23a46ff82d90a8e09140c0803f170a031410d830f064e0ccc65d81cb0952069c7958516818b0114017820119521adc35786b31a7a1cac34f827314160c5c02c85cd09760314082822d053e07926c5c1cb09523d9a3f5c3f507123c346c1861d0fd5345e0bc81fb03c52ce60bc8f9685b30b6462b48e99c422e14710892b163e23a47108c3f17ea362c65d43a188da0e8422148e99c4224ac58f8b391c4223a47ca8327039612a428c85ed0fe12ce67108bf51f4a00bc02288e91c420c3c08683651a2e0d8c35286a30d621cac03983171bce07cc25b8397196e32f40e5892b0952390c59c85170a2a18741bb83df068d3e9661f8e2192560d7c7d18e2115ee2e346c58b489c430d7c4958af71f460d7c4748e21065a011410d8e431692345c34f873b06b63e845c4861b17253e8e1af8b609f3f11e430d8dc39da2370c29e4ea18c361512505c0451d4123ce29088f291d331347bf892b1c0a3e7c02282d9065a0d7c5a48b61018e35ec02c8b8d0d461aa434f872b0dd21cec6f3835b072e2e247d08b930c3623a423c85e90d220bc4087815902a2115c0968dc7171523a65b08b49018e0cb418780e9068e2e1c23188e9141611bc5c54fa188ce15d41b54f9f92563e7658f8f9b86be2bda7ccc3991c5618ac398874d08593e5e04582a10d2e1c047404d1f83f639c216bc72105ad0b6661f8dfd197a2e1472a892b163e347c10781131d9a085c2908ca9053a150435b860b0c361c8c16c82f91981351e0198d469a3f31bc0fe8f971a3e32a276bc233042e3b5a7cbcc6f1d020a846104e5586c632da6a3c1bd1a8d)))) (q (q (ReplayFast.packedGroup 6 0x117e80d87d287b7121c80580170052142c22f83db102d117e478888b0c1e117c498488b91162c8a243d00b002e0c2c0148487071a197440bc2991fd1203e805801f03ae3584243865d0c5f142c317465d8cba24b4498865b12510426084812b04fe209c407860f04f22fe2409c3511236402c00b801f2056150429e8217094e204c5798816904b209c410865b1049205e40b835f163d205e40b8e550612247c00b80291e360d7c6378c2117ea0a8413c827f1105222e1848cb7065a32aa40bc8ff102e22d4285828d115623ec15d888a916b1974793860f12aa40644984817902e048413f8b2111e2142c45a865d8cba2554333895a8cbb198432e895091e323c447d866111ed2c86184847b068e1efa40bc34f0056005c00f80290612205c20e847b068d23fe0838cda90270d442a0821720160ab440980f7023e3c9c1a78309083a11ec7ae834711fe258e48f8b1d16420ca458f48ff91fe23ec32488f690270a741a88541042e083c409871f1a8a0d7c7408c6e9027402c1a88541042e0ab44b1829d041e0b5413c8e551f0a402c1568963069e048420e8813052640b680c8820a0570c341a880252053212c72a5027a04225643298950a04b21c4436864f10dd408e1a8802b042e07ba810d0210cae19a44af4963a046195c3318962a04725643268954a04323ac32788e2a03f407c473865b11c5407e334866312b54076805901b8fae196c3ed48bfa01622fc32d8663117a0a4c4535019a032196c331882502d2238a80cc82712b605a433488e68773382c2fb8e4e875b0ecc18583090fae0ee41d687c6a02f00ac00b801f00523a3280ac5c50f85404627187d690a71344186901510a613ac27a893720222522367c02f0d9d405618684db09be134c42c901110a1404e27a8852a02316ec7f3500f8f9e15243ef4b9986be2e62806c5c30351402e7f78cc09027204c1688d5511cd402644382bb114d02ae20980ab07ba0e3a430c86110ce0adc443486185620abc43050078f660abc3db50058f761f6c801c2c70f65400600581849fff13441a287be92030d3c2cb89009ffb0c24771c9fb1dc53d7600f801715e528b60268f5c944f28b415782c7144d22d64988893057622d27fdc4711ab124062cf861512013c960588f2501593fe65c4835b17093fd62548b8c9fe7160c649499b9fea0d6c7fa899b1fe53fd67fa899b196d3fde72a8b849feb0d8c5c24ff386be2e227f8c4b5163e0cec65a43fb86fa0fea5e5cc911fae2f2a7f7c35f17253fb61af8cc09fd70834649499b8b7e14d40088017094a22341ac4989934e2624126899a9fd30a340594fe78962086c2564fe5843a3f8e290853c8ceb17dc2dc86750c413f8620b88749e8b0bc412a870681a7034c2d58f449fbf07a41524fdd87ea107207fc021002202b207cc0ff02322d8407c8b508feb37743fa80ce8e4b389c321452b8a561c927edc49109960c340164fd98a36157a02ec045019601722c8c61b04363e7c2a08ee1095630641c08dcc893f08240fa8b70893b12742c8849e9faf08941158c769fab1fa44468d3a9fa70d5469d4fd1844e22827e7c47d0d213f3619f84c51cb51d16616822d0e890e9623d83a49cff1a7c73f435587ee0d5445b4f99850e0a3c0d44f498c22185c3f44b2b83ea2caa797c1b900661ae202fc33900bd10fe21f83aa9cfb0bdc103825a8adb01341a080688417082c0dc856c9bf7293c3c74d938f1e04e40458d929b170e9c1924d2b86be30fa687c6bb19db1b640784ccb86a634cc6be4b2b844e08423b4c2270ed11bf637e8e848d73010c59586b91a5515b62b68e7c8ff30cd41b5439f8436362a1b6c96712fe09544b840d18cea35d205dc0bb06da025c1cf87f901a1189e2de8626984f3f2c0a48540982707ec7404b7d88a22df23c5c2330f152fee29e821b09612f66208838c9753139c4f34b7d86623e625b3c3051ee12d363768184968b136c3e947c188e204ec3e04b2597be343c4994af5805e3cba572c22b1cf1273e4e282af139d117e22e845f187d13b627689fe95bf27ec4c749998c8e266256ec54109652b3e32389ac9473171c25949fb9bf627ea517caf516fa06f45b347558fa61ebc12687a888d71d542354817902a205c01642e9877e19441744a11930626143238980941f283c51784f7147113c627484f114211a764bd898109de259a174c5d50d3a0ba2566c07f047505860b08140947f044c51f4acb896a32ea28cc1d50a31046e6648b8d02362fea51fc107182528de6138107171928d625485188c1b183c3068cca9427284c51a86610c9228da51aca3f0cce28d2109c201042631d24fec35f175127ee5928caf065a32ea276c4e313f5137626f89fc8407080c5b840d589ba03545a2810b1699035608180d489bb04645ec427b84f613b426e8add09e62b7a26ec4e109ba2b82276cacf1596136c566427b84f6278c27484ed15c92eae6768baa9e4f0d7c65b4ced86c62e325d5cced06be2eaa0e0c1c10b4e1bec2ea4edb8b0232442b58c868b0316042b68cbe9d3703946cd4d9d809a03946ce4d978a72189204ac397012915361cb84b71e910e961d2854c930f04c44c3497d87123afa4bcc521043205ec318cdcf0a8115962f78d4b0b7214f22a6c0e71e4d149e09a8d96878b20dc2b243bd846a149a18dc981063625ec2a6897e8637) (q (ReplayFast.packedGroup 6 0x4241dc8c8d0616129c805830d0a1640744a889550c8e25646b2828711720aec44d4499918e142c24343e7850606d41dc810920160bc424c83e7191a1d6c2f384df0fde121c331850b11f5137e6438309190a0cb41948b1909be32223f7c4870a1623da2f3c4990bcd1d6e08486658dfe402a2a7c35f190d13ee6958b6087cf0f9c14144df802e007c6b944998212402c1a8830d004a0bdc244c84b09bd0f9e12a87d287a300ac00b84a903510a0e27d83d105060a3414b884110260abc42143d1850613ec33283d10772402c1a8830d06160c241f384891a0e14fc28a85131aea3a741448423093219ac33489291a1610e441d891d017a04fc48585c108223c3a24cc8bd055e227a244c2830aca409c80543e785061594805902709f60f4418583e6850713ec2b283d120160d4418588470506153c40b85f707ae14fa141c565108e402c46f8283052e4082141c56509f6211c14488870a76235c2da88df0cca0ee4296900b061a0c2468385f711b6357c6ba84890a8e12643ad87510ec21dfc25e82830fde238c2dc87e88fdf108c18586671bba234c1d98439119e04fc46585c117b113ee2b283d1201613ec3f7848690a3321c426c35f16f113ee2b284fb201519962b2900b0cca211c426900b0aca199442388510b72215c32b854910bd214642388570cd22162426c85b0cc6215a409c351061a00942fe884b1ec919961e88351061a00ac012866503e2204c28687ef160217f47b248138cca0d4401581f10aca402c4098d09102f408446f48138aca1994805902706a200ac68481f08fdf0d44286853c8fcb2f2c3f28fd7045e31a23f2cbbd044e2f02332c665201604241e88565043a0fa42a7886710de0a243298871055a2184432466587a2199425483511aaa14f2332c5650512199237fc2f705f230ea332d0070f7518be15787b28bcf0d4429e4565851e1ea22a7c3510a1a14fa27fc7d30fae193c3ef43d1a0160f442b282f105260a3c27f854f10b515968058487052e13ee42b88470cc6216a1e8c4fb07720424646900b06a20c3400b80250052212c17b84ff0aee334c2af85f70e2e21d42b28847110e232c14a83d10fdd159600b8029051e0a44420884d07a21f9227fc4ff10ad153e32d885889f70c3418484ca89bf2de41b18c8a87b70f4c21c83a887730ee4268810920160d4418683090fa616142b78c9107b6159414985e709961fa42af88db0bee198c4a543dba0161f4c26883b9061a0c241ed8487204213ec265894909ce24da1edc4d10fa60ee41868309051e132c809894887730ee426f83db0a9e136c14788e28a9f0ee426f83db09ff0a3c46f44df852e0a4c46f84df108d0ee6268900b06a20ee41468565052e179c27f854f0c5e137c33188510a76216a317c54f1276215c29d84e512aa23dc33283e31251153e26984d910ad0ee61dc84d509a625421dcc2f12016153c268830b12a2121c49f83b92041153e17884d120160c2c2e886690ca6121c49d8959077314ec1dc45498bee1fa2271cc8518da07e45c143e994462de41038b6887b740443d4439d8b7612c20efc3e900c50426084839d06120c342638351004a077c29f8b0107b62eac271893b09aa13644a8829710ad138e269885309b60a5c49f43db86a204241ce81df0a7e00941868b010612131c4a289371756214c27382971291077e1a8900b02120e741ed85411c160c2c72784fb12f20424805839d07b6382c0ef802b002e0a3414b81a283bf0d448058109073a0f6c2a085fd06120c34263902509c640842a781df12be230c26d8fc683bf193c2a488bd04c6077c43f454f9292193c4a645498c9e152442c84df19a5138e8058109073a0f6c81283510a8217f47058309061a131c4a8894512b222e432988df03be21f413182871d2d077e0ef854f18ed0f6e184830d098e085c7f3853b0b76121c37f826507b618bc409885312a2251427188569027334c639822f179118be43e887f0cb622021cec1090c5e0e741a8900b061a009418484cb0ac21bfc4258baa8dff0d442a08261090d18be1a8830d06120a342b282970bce132c3f484ff0abe17dc5fd44ff861a0c2c74b84b118290e761a884ff096e158444e86ff0abe0ab431784df09b6216445e825f073a21bc15888e28c5f13fc25b86ff06a2157c156889d0ac2254445c84e310ae097c1ce886d0562237a27fd00b021213fc2c1862f061a0d44012884b1fed18be8058109203613fe18683090996251227dc351061a00944258d70821304245c2810906a2402c27d862f0a7a1f4c1848b83002e007c27f84870a1614340338af7065a1efa27fc57517220d44130856109fe406a317c10906a20c34012884b03c913ee1a8830b0a7e15041eb85fd09f621b445c82b1056e237c143889a89f70d442a0830b0a7e0f5c2fe90230bee246c2ba8b911fb213fc22f8f8b16d104261a8891b09f60d4418680252052042222fc351061614fc81283e78bee0f5a084c81306a2246c80585410a7a085c253810907ce09fc22f829320090f9e8058017003e0f9c0eb862f090e203e148806287cf402c00b80290612117c285828d101e0f9c14c8fe9015a104c47882a5123e22fc5858b1687cf0d3c00b802907123fa41f38418901f255444d82c70526237a243d01f12aa254432f88de87b7007c13080808213402c084880f07b6) (ReplayFast.packedGroup 6 0x2640eb83c30bd20ecc32284d10fae169c2ea87850eee098c14085030f9e1efc0e587d306a20c342c7858d06d2151c807854b0f961ebc239825f0c86165c56e428189a21f4c04c8645061a0c243e685130a5e133c2a3858c84c7071413081d70fb60f0c1d980990c8a13442f487d70b4e17543c287770efa1d843e982450a1e14243e687cf0a5e172c2c687af0a8e403c12f82630f5a1a4415f8473127a1eda130cffd06120c340e284cb0f9e1f4c0e4826109b6134c3eb839d0f9909860e28309061a132c3ed87d306a2098412f87ad0a8214cc66842618f9e1f4c1a887af0ac23f020e2c2450f521f6c13081c503871f5c3e981b19a4213d43be869b035e070c02883c2835f0264322830d06120a040d881af0f9e1f7c26785470be509b615a87b6838b091413687d3038a0f0e184834712c61efa0e2c4d10f52005c00f805100ce142c28287cd0f9e16bc29781c503060efe14687b2838b126c0e2426d802e007c1848ffd068a019a130c26104da0efc3eb41df802e007c0ef426d8fb6098418083b301321ea412285d10b4e1f4c34484f5035e09b21dfc017003e3ff40efc1df00cd0c06180809884db1de40288ffc84c31f6c04c86450f520914186830909a217a43e987d71a421df43c2869b0eee0efc13686890fbe1b443d782610f5a14cc2c68547099e403a136c0990bd20c3418583090cfe1eec13682b51a0e1edc28a8d650b8e400a1dfc0990bd20c0434841af861a0c240d781b10f5e341c3e741c383861bec690439d861a0e72101c3f704050ee61a98442874307dc791437f866639da162c2cb14f50ace2518b4e854711b41bf428386e610fa109c2191ebd01de017807680a70004029420583f62ce2101c59f074107be2b882048367081c52c416b861a0c24283412583661eba084d01702d21e8204cc099024a03e607c811902062d4207ccbd5020e2d2204cc0f90132049407b801700520a6405640f9851a02663eb809901f2084c80540f981f2402c24380f911c6026604c81090506049407c900b0f76170c2a486530566230a04cc12501ee03e480580170052026405a85c103de10440b588d30ca2152447541ef824a03dc00b8029016a170407c810920160c2c1c6861f03de17dc1df820311a5026607c8099110e03e409282b9195a229a04cd00b061619ac3298669013217041c98411125102660848625024a03dc805834f0836026417c82c505662f6c451888308e220da04cc2a31a120acc4418099115d0a8e48a809911450a0e2e186d282d719ac3348928824b0a8c0b581250f4203e48058283090e19a4335841512510a0e151816b024a1e848058283082a0f0c496428385060a8e0b581250f42042480582a3082a19d41dc866d0cae24d2151c16b20160a3415187da878719b43358950877f0efc49a865312590efe335865912bd0ee64ac865912510a8e33182c711350a0e3eb900b02d6084e32f87da84071944475416b81f21eea092d00b021218343ed81090c4903e680580f9024a05a4141816b040611c41498d751049080e0b580f9024a05a4084900b0c4a1834413416b81f204940b4802905061f4c00b816b20160a1c056821301aa11c46ba4125852603e4101816502ba051c09284d10212402c32e8625082e0a1c1dc83bf125a224c3fb8835120a02e41e182a2877f199c3eb43b9925220ec3fe89511216226c05c83bf0547025c3fa4203850e080c00b8029052202b2101c34f04060424312841b0b8218842fb8283a0160a4c27f4203a0161974146820310422554168889a84070d3c20e80d5104e198440e40f981f21f4a088c02b002e16fc80640f98526402c084820306a21d6c18381250056005c00f80290612189414881d501f2098403185631aea17dc31085bf0a320d1c23687d70cce3a3207cc3072016042410182910eb60a1c015888f01f2368c088886b0cce21ba07cc017005202b408880f9101507fe0ff8c75171e07f462f42138526406a101c2030afa15a465f4203997a15d466b41ef802e00a405683dd01690496084900b0fa604942bd857d1975049666885831979044673482130405042608883db050606d40848307002e007c1848eb11dc504460928351022214f425383db02120a4414387e92016197400b8029060e164c056890101aa40b2088c283036a04248058111091204941f4845e824b0a4c1ed411187b60a4c1ed8283036a14ec1dc852d20160d44186802b002e009428a81ef050e0a447cc884b093204444a0893b0c9e24fa088c30b030616d424e8c590ebe1d44088877f04e20244151812507a1126644d889f0c9e228a1e8c90f1216193c48a42a3812e0dec2ed880083df0a0c0da853b07b607bc1a8830d002e009401483090bee341c14383d10522212c43a80b30932093449d889b0ffa0a8c4854499802e00a4059887910e61f9c43b82a383060a8a244c02b002e3aca1f3c051068d0b6616c8c2087b70f9c3dd41ef86a207bc29e8109061a0d44012848883df04241dc8c8d07ce0a0c0da900b06a200ac18584a907ae31441ed853b0bfa07bc63481fb10ce117c183850b09be21a21edc109061232141f384990bce239c805830b0612121c46f88b30cc2192446d88d311d60c441ed88ce8bcf042414181b50772323426f83068933402c1f383b90212323424c85e711ee1d6e149901c8bcf))) (q (ReplayFast.packedGroup 6 0x317205cc9f709de27fa055c1f10922158204cc11917e5015605a83e1015900ae1af8b8680530cb457b402586b6332200fc63507ad005e04c801700aa0c3418586450cee033c01284b7005200ac2e187d30fbe403c1728f490b4617c42fe862d0f6e1e5415887810f5a02e400f402b802e015433b87df00520094322802b0f6602ac3ca8781168a37e2055c0cf05ca00a401284b7002e015433b86450fa6403c3db84db0c5a37e42ca877d05861d843d684bd1d3a0492015c62f019d00a600b80550d021f5a012c01700aa1a043eb80250f9e00a4067801700aa19dc1a880bd0ac600ac3d982c30f5900ae06780551d3a401a014c01700aa19dc06785c3061a0c2c2d185fd022217c4322830900521df434d87df1f8618b2014c0550b860c3418585a30c2619142eb85dd0b560ecc6a787c2804b005c02a867709a200943e7401781560154186830b0f76005c2dc85a30bfa1edc15783be803f04fc3e64017805600a400b801f1d1a02ac3dd80550fae19ac805816b0f66170c084416b81561eec02a82af195a1eda088c2e505be230a084c5490d1d033e05587ba817316a426a85d681570a1c067805502221f0c2e080b9002e00ac00f802902121044746816b005600a400b801f00aa04443e180b90b82033c08484111d1a10043d981470c8a19e434187df075a02ac23581ae82d7015408887c30b82402c14985490fae19443ef4109802e0c2c014839305de0e32067c05502221f0c2e080b90f420c04186830b060e168c3098116817302e402a80cf082e049a067c1110f8502e60ae8165028e015407b811106161f0c084879d0f4a1f4c14385c1082e0e340b580b90f660ecc04880cf0daa1e240d786450caa3f842fb87de835f015480585ad0d061f5a0b5c30b082e0e4a012c30d061200942634111813215940da8055061a00ac00b830b003e00a433c86850d061f4c3ef8e8d0fae13d42d580ab05da0ba43d787b70bfa3a743d68f490b4616fc2e181110f9a087c2988c5e8157108c21282650f8d0156186830b00aa06bc0d880990c8a07041d980ab0fb61f4c3dd8ffd09a217a434486910fae11cc2ee87850eee0ad43db8d65127a171c2a3816b0b1902ae0e081b1013202ac00b801f00ce018c0ef8260838309540e041c382be386a0e0c1af0156070209fc19f027d07063ed81c30f5106c61438054835f0154055828703d1015602a80ab0f521f4c12887ad0eaa1ecc3ed82bb1fbe1eda02ac1c504aa08840d881810fb61f4c3eb826300aa1e74148900480ab02ac3d487db1a421df434d81af0f0a1ddc32d80550f7e14043d987db09a20c3418582bb0f6e070429684a70b1a359480741c18b3a0aa20d8c1c509a2095405587a90fb61f4c3eb87b320362acc0d8877d07661a6c0d781c0838b071405581e9002e007c4078ffc838b071464687d304da09543eb426d815613d43d4426187ca1a4212ac0ab04aa02641368ffc84ab005c00f824f8532018a110c0ab0056005c0d483510a7a0714110816b18a90886055821f8f521ecc0c187cc82d705ac3ed402586a2005c012801f00520c247ed855e83d31ea43e982550f7502ae3ed80ab043e088405581e90fb508860cc816a843f02ac29687db038a08840f4c7d30a661eb209fc30d147102ae14480ab06a2087c2a087db01320a3c29e813f0d12093c0f482ac843f07140558281057e1f6c1478261043d0afe3d68e0f16da1862140c7db051e1eec16387b3032a0b2c3d6426d8bd20f0a130c7bb03d209b2127c26d201105ae3e6852f0fa502ae1a880ab0ac602f43ed87df0f5e1f4c3e786490da21e543b187810b961f3409f87d70b4e136c2eb413f8a1a0982055c7db013202ac33f867d027d052e0a5822b044e2efa0a5c39d178504fe04c8645003e00ac00b80290f5e1f4c74687d7075a169c0a580bd027e1f3c211863509b617543be87870ec21d5c2e587cd06ce0264322830d061611a42d184032029052e2d387d3013219141a8830d0612151c2b084cb09a2142428185d50f7e1f343c283690a5e1ddc2c5413f8b4e0264322830d0c8624f42cb87b7017a1f3c2a584db0baa1df43c287610eee172c3e682bf0f5a066471384b30a1e14b43df83690b1502f61868309099d02ae3ed8099038a0d440158017003e00a43dd87af0fa6093c17080ab017a05ac33d85610f9e3a342a58c9b08ae328a05ec7af0fa6093c04c864506a20c3418487d70b4e0eec2b084cb09a2142428185d70eea0a02055c7bb0fa6026418680170616007c21186370c6a168c17e867b087a10e423987d70f4a1f1c1e883c3029602f403287bf0f4202ac279813f0f850b860e287af0f761f4c12787db01320c3418582e10c6e18d42d182fd08ee30ea17ec7bb0fa6093c04c81c5069e00ac00b801f00521a44746816b0b7a1f3c20c87c30a96100c65042e18f5e1eec3e9824f05c202641a883db05fa1a440b58561077724f413642fd81321914185830908fe19ec1d487d70f8e169c17e87270f0217242eb83bb1ffd0f6e0e28c3a87a30c241a281d9068d0e761178c6a84cb0c2c18483b084c716cc2d3889e84c30d44186839d0b7606642a084ac838b0714122830d0fb6026432287d304c213440e581d707860ecc2f487d70b4e17543c2877704c60a041e8852d0a6612cc3d685c704ca1ecc16387ba87a309840e282450fb6) (q (ReplayFast.packedGroup 6 0x113c1b5850f0e7e1cdc5c987710d2622847c98223084d07a619480450a1a0b7c1cb8715171502f61948579061e2cf47db8d2d04563eb4360844b08c21c447328b9307d2096c314861b05e21a3202dcb9106ba2e3c02d8af703b23a6a02dc47b0af20cb4022805b037202f42868f2f03d21aac1cb8b3d16e21c4438a8521171611545c985e90c362fac34881f317c1143e23e861b13da0ea675183a907ee1062286c0bd1226379a281c35f171a140c0f28b3d02d60412281c35f171a0d7c28184f3170e2de41ae8b8f0a122e2c1d0807103cf2d440f38b708a130ca41e3c3c716a1140e1af84f300922de41ae8b8f090e2e4c2c4850308aa2e2c283c7d10741140e23d89ee8a03011c68a872b00f23504111812d0ac2233444c44ff8a361fb20efc17703bd13ce1af81e489df15d464844df9aa6115c7d544d588aa0daa269c6c1044a2b6a263c4c70d75132e2c38a48898f1bbc76b44bf80b22ffa251c1db094512ce22b84b31b1d12f62c48e3689671cf472644ad8072011c10244a7807236fa251c349131d0b8602382e0893b04bc15080fd01e1126e4be816f828a05ba221c1fb1ea1104e1ee873e87e3161c4c943db895e291a188c0d71e3e225212ac3fd061908a62bc8b7882ab0ff4292830c8143001405040499f460794024815506ba2e34114825504ff2e2c6cc8b3c84ab0ca45c78b3d0a360b345f38b9316a21b8c09780fd1ed505567d181e500920d7412a8b8d171e2cf413f8b87090e2e4c5c58467026a3d6435f86e905f20554142c0fd16a109fe5c383a1090e11b45c984670f9109565c68229971e05ae154825480930d7402440d387ea07141408b7080932e3c0f28b9100923e8c5b48b8d07e2034c5bc413388ce2e4a069c04705022dc405fced5045a0712044c57513dd01260f28fa3093601245c8808916f2016459e4089865215e478087370d2601865c58f0716a101267d181e509362da45c78b3d03ca2e447d1805916f215e4024832d170e2e340448b8b15ee115c025806107120e1c5a480bf08f217a430d8691050e09e454840bf97260bec5a4830704fe043c13c8a1b08262a22030cb8b0af201842448b8b172618ac17d8b49060e09e45558a871e9a18ea044c379065a2e2c57b804b011212245c9408985f618ac22b832d15ee2bbc2bc83e900c22d240878279012e1c24371871f0f2e022204bc6930d9a10b4188855081130b5416e80bf0ce63bec0ac85b104520a12030c4571ac22d440da8f030e1e391a024c1e5172201645bc8fa300922e445c38b8d00c2115c5c540618af20dac39c873b00c21bbc34f80bd01120e241c38b4915ee0d0c04b849502d5025e5a48f9f17261bfc183844281132bdc1a18ac0809301645bc8b87171a15e41bc805903ca3e8c5c5845706d61cfc39d87410e921a7c37580bd15ee012c1a18049045a129c6e68b930c563c1417d860b0ce6107c07b8efb02b204cc0698091012e09fc1ed40498af23e8c5c5845706d61cec34f80bd15ee0d0c3a086eb0e7e1d243888aed15de07947cf849d17260fa437f8307169218ac78280bf0ce62aa404480490b5e08a438d449d8af23e8c24e8ba708ae3c0c5ab449d9ac206d4723449b96d2126c59e8b8f06d21274250cb9100b22de224ec329172215e478087391a623a145b8449b970e2cf40378b8f171a12661fa830d086b10dc00f84348927146c4b044878c3611e424344899f3e08b46e644879f3e2014250822d0c660df46e64483854227221f8c57907e111ce17a8ef888d7115c36b446985ea0be4649445f8c9a280a221c27f04f22a1221fc039040910f672e88a080b7016c2bc8db8886f187476544358406306200fc46d0c3636d42f486870702007c7cf4427825a24620b5c039040e05aa20dc3291e010c4e2e685cf062505ae087816a882f0d542014409897e3eba201cd3906190fc6696822b07cb1b041f0c7110f050f763888e4687b70c1c54243d1842e1502184c0470611005e00b8b0e8787005c29543bf802e10221ddc0171a750eb600b84368743005c7cb439d802e22da1c9c01717610e3600b855a86d3005c71e4367802e39221acc0170fc50d5600b85f886a3005c6ea434f802e2f320cec01703390c3600b83588323005c0c8402d802e00b211cc637090502ae00b851b1a7608e430380aa8617011c73d4309845e22ea180c1f70ed109a60e4892b04361764121826885fb05ec10c8ef685df07ec46842ed83ae366a174c2891ee9095600b851b1a7609541aa8dc50b3212fc2498e1d04390b9608b888885c3293c57e41e1844a078216fc329089e36bc5e941e1854204e465886bb0db234c40f080f485a309fc146828b070e0fca166c51b016d0afe17b867083cf08940fb82a11eaa24e20f0c00b03c1055e150815681db03b40f341578116055a15cc3a105421c72156c5210c610aa675d84bf04a90a060fd8d8c84db109c6f3426583f63b5a131c3f51211098617b825c84ab005c28d806f1fa62c02110c59b07fd087e3088af083e30fcc0d783f083d3089c0dc81f50df9077e29081f0838b005c37b41c18b063ca20d8c139086a1d2c3a986d90d8603d40038afc835f1714416416b84f23bf40c6413f9912322c1bd8bec814b108c7da409f814a000c04f41259b76149a088c2d1059a26aa084c2bb0572260a067c9cd12fe0ae44e140bd865a) (ReplayFast.packedGroup 6 0x131e0248b3d15ee1764214c1e716f10c5e02481cb1f4a0cb4254876f04460a3468e85150d7a12dc3978316818701847d180c31bee01141968049097215c459e88bb0612107611183c78ede2dc2061cb8d01860c3c19584b9068a0b3626689e281870124166821b01863fd457d8e9501ca3d1a061c30f099a030a166cb8d16f20cac7458b3c84530cac5c6406197220794024830f1f460b3476f8061065a01441e381c3068e08a42008b8b09221f046848aa116a1070e196841d0452070a20ec7370e5638ac5c343c783ca01247d182cd1dbe01840378499171601242548f9f065a2de45c9857908aa38c439f82bf8e921dc45bc8b930c56115415f8fd116e10afe10c85210a86182c15f42558a3e09521bfc51d1e150b360308fa3059a37da185c12118590b360f281eb172215c45c58e630c521f020f5cb91008a0cb402484b90ae207ac5c38e63117618ac1118b930ede16445b8837f16f1070e1b5844f170d056e3a2815b0f2501867d180491e662bda024c35f16d201240308d190d4634540e18d1d04460cac3958317096e0d746a3835f172239845c742338b0638da0e1c233038601240308d1906561a8c3958317096e0d741af8b8f1d762cf213fc58309a908ce0308051009213440ed81bd06be0cac187834909962de20e1c04900c2351c3b5406186b60182099cb8b059a2e4a030c35f15ee380c1af806102662e240e180490466160c1d9807506be0124195830f17260b3413f8b8b1f46113c1cc850e8467070c187804909a20ecc023835f06560b7c1a28b8b11ea0e820e1c35f0092070c2b88b908387011c16f835f00920cac5c884b90612120a099c35f1712380c0308133038608cc7d180490b0615c41af8b91061e012426880b706be0cac5c98b71059a2e2c7ac86bb0db23c445a8423386be2e241af8049026615c403085831c060cac26881c3008e0c3c5c88b87172602dc7d98f9f059a26345b88b49092a2e2c0f984c70a61070e0248587109904ce0308e0306be0f1c0e18fa31712011c024832b09be0d7c5c38b8b08da0e841668133124d070e185835f17121f441af83a117160d7c5c3847b1f6627bc5a4845504f22e4c4e1861b1ee608cc18281c286170124023835f06562de40dd830b083a3e8c26f81e9171110761af8b79171201240dd830b06be10740f4cb8b03d22dc2185c1f50615107602481bb06be2e1c20e8b71093e0c2a20ec049008e0d7c195841d172611541b585330e6d107623d861b092605c4798841d092a2d2407b81b316a21dec37643c780920184701835f06562e4425c8e6f06121ccc39a872f0ee21b0c39d85511a820dac214849080c3380c1e3806112561092030c35f009213f41af80490656155c7d1846306d61cdc34984250ab6146c0378b8906a201822adc35f16f20124195846306d61ce4698804906be2e440f58e850921155e21283b3061e31141d783b306be012419584d1061e0d144ee8b8a8a570a84431442586be2cf21e3c35f078a0d7c02483c7084a13f62c38b78884b0d7c0248b3d16f2012c3ff81bb0102088c5b8849f0d290f1e1af8049078e15c42c38b80878f380c1af8049078e3e8c5c88b7909722cac21284919712120e5b883691715109602481bb0656115c209836a878f380c1af8b91167a31145c5835f16f22e1c02484b903760d7c1958b8908f63ecc7bf8b4907d209e421287110ee21a6412e8551078e13f417886291726174430d868a884b06ec25c832b0e661cfc61188c11c9a002421281850aa21b3437643c78c8a11543158557140627bc1118a151231098e3cd8263025a0e5c5738d40878b24ac59e41eb8656113c6d78d02816f146c11a82171daa07ac6eb898d0b7e12440bf80b6846711fc6f840d380963cb205bc071046a0ef420b83c4809301246fa40898466085c479404980923e3202dc08b0206028a024c089016e0d7c024805b078e034c70181e5065a01441878471090614ac5c3834717222e4c1d0846111dd14ae1668b908907007c5c88b930742075404940d3878e022405b835f1c06079402280d2878f016c1af8049078e14ac59e43c7811202dc196805100b60c3c1af8049078e156c5c383471712116c4f289df0aea11dc5c943c7811202dc1968051061e0d7c024805b0ab60f1c59e83470f820da46848b7109062d422adcdc916790f1e0288b8f068e15ac4f2408989e60d7c5c58089016e0d7c024855b065a0f1c5c3455b80ea2d4424d8b4901f2364a2a4c0450a673454298cafd16a109b668a872b04da3502297c3f9061902261af808903c9109e32789ea8113380c02d835f167a02241548b9081130d7c024805b016e2e2c1878051065a151c213804501122e4c5c3857505bd022623d80891725109e30d83050df2109c23e868d042e24f45b88b51068e120a295cb0d172102de1af80b716d1031648b8dce8113115404440b780b60d7c062835f171a0d7c0f2805b061e0d7c024835d0a560ca42978b3d171e3edc5b8853108e20a045c8851b074202dc3e48461172514c61948b3d078e2e2a297c0bf171d14ae57b8705170d149617f8ffa8a1b3df411987c48a0709e408c809e884f0c1430d847d1b7a0a5c34841e980e20e8202dc84d06be016a05ecec30935016e281830f00922da40f28b91171a15e402d8b8706520d745c780bd03d22bdc6228b8b0732))))) (q (q (q (ReplayFast.packedGroup 6 0xa4187851b09ce32d457c834709d9061e0a68363094600a40c3814d03020c5a201c34901b5061e0dc82090302146c0b584870936330417b8bf504f2046455e86b70dea1c8c0c382dd092a253a0a6c029029a2c7a06dc47b1f4e036c1c48d10829b05341b184a300520c3c201851b187e27ec1a48c210f7a0d440a089871971100e2018c57187e34d45b28219178a13a6637826d822624320a6c14d04da0d8c2518029061e146c1a38af9196a2fd444b84e884db05341b184a300520c3c28d834715f232d41368cbb105613b6351872b1c5613a665c87bd06a109b662b803f0242146c20185230e8a14f4660861d0c2a0bdc2d189d105223db20a6c363094600a4187847b029a13a41b184a300520c3c28d89fb1976315c5fa834910561a9435186b109da2f144ef87bd04da0d4465c44ed960631bc0fc8119157913a62018c5717ea34d45b28219178a04644868c6e829b11ec1c48fa70242036c0a684e9051a0d241f944e9965a315a273c1b9008a1fc43a144dd987e354c65c44d598ae0bf463744d386c6128a201c4a918ad05560aa8402898f11345d244b39e7a2bf2251c029196d128602380291aa6350c618449f8052321a248c6dd0d7e350a235c20903f2313a214ce5503950e060148c5718de00dc1048380883b00a465d431780520c5a20dc9fb09450ffe2698d0c877f02341ff439f8cee35d21c0c1bb008e343411286bb0d7a1bbc3978db11cf213a46f7432b84761582110c3550442188a130c58504c10ca627684f509b90c5e13181db061e0d2456f431593262644273899484c7098c58f40ab8156087215fc1f7040e313a131cb11193206f4629420398de07dc64341eb962228ba0e5c0291709070e0148bc482672de424f8b6881e7000c07940978a3e0df2024c38118320c32014c35f06ba00a4024830f04060e7c5c7406186522e1a014c0290266025c0238061028e2e1c5bc871906523eb2014c35d038607ac0148133012e011c13181e50092080c0e58b8f15ee12a448d83171f3e13520e1c35d03d600a404b81330386011c0f2806100922e3c2548f9f16f22e4c2338fac83d70d7402481eb040635445c74203971e08a46fb8133012e011c0f28061097215c418484df090507ae04b807504c60794030814700922e3c0e184a90bb23e7c11f830708d21f944d741c384522e3409980971d162de2099c2631721025e59e835d0406098c030814700922e3c5c88b8b00b22de42bc8133012e070c5c38af70836176439f831516e1025e02484a904c62e445bc857900c2115c0f28f9f17260afc315873f06d60cb457b80970bb21c2409bceaf16e104ce1318b9100c2051c02c8b790af2115c0f2804904522e341b581eb0e7e2bdc3b8813702662d242598b5084070d7459e820303ca108c131840100c2051c5c78b910e322e1c2508491065215e41b5873f062b1c44757426b871635f2101c26303ca2cf41fa806f171e10dc1868c1904060e046da4263820a079402482631fea2bfc249826b16f216245c9426b83ca01840a3804904c63fd457f842884c7079402482630b0609ac10d898d172509ae27e826386561344135804703ca0184024830f09be098c57f8a570c2a2e2c25283a1004223d472783fb0689098e030832b04d6011c26f8b8b00c2051c135832b03ca098c1d0846905c509ae28d81e500c201241358ff515fe124c235853d062a2cec2c48b42862b3fd457f81470926146c183846900de0eec1d083bf081e0c5420e8457145511ae02481e504d63fd457f8061028e10a6249830708d2275220ec0fd16ca2d7218acb65175d09ae0f2804904d62bfc52b84ab094a1854298426b83ca012413585870b062cec64982df8776392c249426b809207940308507167a2e2c5bc8b51160611ac5b841e782461e7a099c2fd16e101861ae81e702663e8c02482df03ca09ac5c780510266018418780490a36086c4c6891b15fe295c5c98b8d069212ac25286150b0623d42018b8b0a921cdc13f426b80923e8c135813285bf0cb4135cb8f12462bda0f3c04900c204cc0f38133009201847d18b41046e071c58441e7843609ac59e413396f20d745c781e706520b7c0f280610a120c54214813283cf079c19681e500c2146c16f8049170e107468a8737098e12a44b08b930a7a38c407584550a85131e196830f00a22e341a4858713c9079e16f81e500c201245c38af70a1e08a45c68587083a345439b836b03ce2e4c22a8b8b0742073404941e783ca0b7c0308049131a08640f3441d883a012216fc35d03ca01845c784c7008a2de42998517167a01bc1d08b8b05be161c6fb4517971e07940308533167a145c2abc06f0a870e845c545338a36012429184a90a7a185430e85319faa2cf228bc4c703ca2e3c0308fa3170e2cf423d83bb07f20fdc5c68051061e0d2419680490b0e393c2498b9308aa2b22263c4c715ed143e0e883430bda28d2263cfa300923ccc59e44bd84fa3e9a214c73709790c567d180491a2a1cac68e8d4112720c54111812d072e1dbc44c8b74883b24e420e8d1c80c304140308b9081870864755406180c2012406184a903ca131c028832d008a10a410d81cb12363b547508b3d09ab0124254830f16e22e4c11785750612399425b862b0a2e2e2c21a8346885301840248b3d0852132e120876e898f01242638d5115ed) (q (ReplayFast.packedGroup 6 0xef61af8b3d06be10a427983eb0eca0ef42118b51170e07a409780fd054233b435d86e500f63dac11184ff17250fae27983bd16d20a145a88b8b025e115c3bd86e30ff6072c5bc8b93131a07cc10b8e7116e10ef61af817116c10ede02683ea844b02ac65341b78d5e344c24e4171885208940db8de1076e05c462b8b85197630846608c8707d200dc083858505ee06ec41f8072876f06dc2148225090e127c24883bd170a30845fa8f8108d508960db8ff683a70cfc0e988e4836f0d7c59e842909e637840db8171044a1d9424d835f171a0fa45c98b8b01f22da45a88b790ef606ec3848260844b10a427981b71bc208920b8c98d043a05c40e2422586be0fa45b48b8d16a22e1c5bc81bb044a2e2c0f483a106d210fa112c587066a04e42278dad1c9a089439f8b710e2207141308171172506de27984290a360edc072847b067e3f3403581b710963bac6b3840d1ba50ede21484f3093e121c1af83b684670cd411943b7970e0edc5c5449f809a0e840088af2892311f430d83050d22051414c88d8876f2d442278139076d121e026803b15e50ede5a88b6916923dfc07c8279011603bc36d86d90d8e1d2c051809b076e10ba224c5871fe50ef610b83bd106e20a221fc21d054a14aa05bc279023202da214c0ab194e106e0558e06881f397c5ca43d5825203543cf43bb86be2e5a1acc12915750b8628d823b0fd908de6378c211eee2fd20f3c5d307322b1a0a6c3550e2d02de80080a2815700a45c2814d005202ac05b842915fe295c25284ab0c2a3f545e2414d805202ac05b821b114a146c0a6842906a2295c6aa8c6f05b23b120a6c0b7029a0b8420d414d815602dc45282370052079c35d86d9187e30840a68cb885c302ac28d891a8553080463742378156146c48d80ab00520c3c21489230806308458f8cb9181e2fd20f3cd41017a00a42508c468397116460b40b78052308405b842883871abc11a40b78386146c05b835100de0fd40e280ab0052072c5b98b3f0542079c4428b63025e343c6a141e7861e14944be834715f20a9445441cb8a360d4403783f5038a02ac01481071dca072c11a86af03ce2f1211ac073006e315a0f3c0291a2a350c61f41cb861e14944be8121068e2be440a41c38a3602dc1a8806f07ea071401481cb020e070c0f341cb96d62d2c5b984ad167d070e1a8806f0052041c77281cb00e61abc28081c2839700dc01a8be4816f00a41ea8885046a072c18780ab016e00a428d8ee505c20aa411b8ebb12560eec6d28d0906b2103c458853c85532ee45dd8bcf177e00dc7088f10846b00a41ea8885015608d4154843f173e2cfc5b98b6309223c4221fc0291dca2f14170c02905c10d661a489fb05b2289211ac23506b10f5601480ab061e10fc05b844918420f54090849b038600a42438b9f1742128c5cd4487808e00a40838ee50006318c6798c7d19d200dc0bc832f00e636cc4bf43d580520f5459f8bbb17662efc0838ee5006e022c1508ec700e50f56014804707aa011c01481071dca000c2438c63180e00dc102444980de08dc75d8da51162124c1b3443f815600a41548bc5184202ac01481cb089207cc772843f1bad1126014810705c332e4001c2e10ef6000c4ab443f995a0ef21eacb6b169610fc5b9438182f608647b342df82162d52055c0ab039505367888c6e817b04d41ea40ab85be070c0a6849f05be112405e80ab0702106a251c32f09450e0601485d9070102ae16f8029178a134c05580bd097a02f4224849f005212cc1068979090d12ce4868101984204045fa448798fa306c7148be8817b0b7c0148bc509a6127c05582df089202f4243841b805232d4610841b1972128e02384b2890f00a465c8cb5178a0e640238cb5197208342438bf502421d14660845118422f1465c8a4d15fa3a242174487984211ae5268e12862f21142b140bd85be02ac24f84d3005202f465d8c570376082401b849b17ea046403986b70e221bd413081b3062e330205ec14d0156134c22482df093e00a41a180bd17c6083465c8bc517ea046403986af0ef630821acc0710a360d642b0822d1b09112616f849f09a600a41b48381978a3084637810712190c5e24a849285bf02ac0a6804b1e320534269849f01560b7c1dd83f7188a0c3c1d8816b05c700a41878cb5068a32e465d832f13b90b7e3c9812d0ffe3ccc0148fb308d630847098bf481570534269849f01560b7c0c08029187e2f141718cb9008e354c35d86d9184203ec6c7890d09aa2fd216fc029187e0e0416f80ab00522f140238317026a354c35f874d1d6e32d21c0c0ab093e134c01482e3978a0da427442df8156127c26980290a3630fc62b8bc5006e082402382df090e32ec1c0807106a21374089894285bf30fc66082fb05be32e426e86bf0dd23ce461042df85c60d42055c49f09a600a428d806f06a202ac58182df187e32e46108c6f1982116436b40ab893e00a418780ab09a5106e1978cba862f00a465c40ab987e315c610816b006e082407d8cbb00e606ec35b87111c8a3304055898c830f1124788414d893e00a458f814d03020c3c0dc841b008a05340dc8187041206041b184a30052146c18b8c3f02d6121c5e28cc105f636ac637807106a2137465c86bf026a11643748ee8830f00a458f8187062d0cce198833319d50c5e0a683630946) (ReplayFast.packedGroup 6 0x259403f8289051e25b44b882af058625bc4b48219054d01fe4bf897b0f3e185c51d851b12ce13ac1cf836d049a0944143896b12d2003c10c823b02aa01fa1cfcb1b187a031c5f84395953a2a2c15d8ab6862b0d344b98acb09e2283a179cc9906b6327a170c02501aa1a746fb42c185c22a8c53e82c1151d0bae3368655157d0b865188a250576287215bc997133226520dbcc931fd606da14dc3fd0c1109c622a845d13f9098627983fa844b279c32389ea83ef0bac07f41b783ee2dda0d4c449190e16141fd4025801600941798173809a3c620afc22502be0adc5bf415f93760b0c4e340d981b23f1455340d981b20b1c15d8a9a81b329fc15a8a88815b02e46fb40a793aa275c32789da804b002c13e800b05e60364012829704e23832012c51b00160cac01f81ab015a0bcc06c80a7036e1d7411d8da5004a0b840af4025854a09840b98303072a009465d80b9862a02e427a84eb13f1009601281a9062909860b4839f081106de005803f03560bcc152832b0a36036405380b31c1a006c010828f072a2b346d28409075a0e7a053c00b04fa029a0c8c261063d029e17980d9001606dc13881b705e602b4005803f03560cac28d80a702760b840c882598476158a0c8c51b02bf18e47f0853c814f02b40db80a700160cac179815d02be00fc0d582a514760a6c0a28ddb0d4e013c0c8854507da1a3c2068c8704b20fc41068224881b1a3c0128449134e275416182b115010fb62ae840d06de0c920dbc00b065602b4179803f035602cc706801b011a0a5c1f6823b028a36947698441036d0fb60ae815f1c820fb46f982611c5d0fb6152851b001628ec2af83ed1aea10264de89cf056a0b1c4dd43ed8d2218cc57842f3824e02b20d5c17b043206aa138c297001e0fb20d4c025089202e2056c409015904264b782b112e103fe4b6810912dd02b6005851b05e609c40d480ad1476036407f8b2901620e0416f808d054a0a3c18d85c106aa168a0d4c00b007e06a406c8f1685e7073401f81a9004e0bca138c0ad001609c401f800f0352009c7a1805507da292c65d43cf879e0c7a056c0ad001600fc06c8b290162006c01381a9039a0a3c0b6817508760c7c1ec834c85d7106c1758bac8837047c0838c36881b1704583431b944e286c50f82b5143102b60568271851e002c0488181022e03864bf896d12f625c42da8271105e1dfc14b89810cd20c6a056c00b007e06a4013803f015a038408b82f300aa12d44b9411d881a2e7408e8b4a881b047c08c8c04881309f400542df9e960b7c5ce432b80160cac10d81c712410fee72a8ba48657049c19543f1973a131c5cf432b8656002c10d82871c7d0aa61548b84865713cc442832a8707393c0d78383036d0fb61e68edd036d0fae4cd880306aa0f7601181a285d7042c5af42c585d6297c1628a8d056e2a7a1ebc4bb14110d9e1b383d715260b0c55843d7859e0b2c544436794b629ac1638a648657002c10d88a512d225b416782b7130635544b742eb85e22a0c52f426187da0d3212cc9c1134a0b3c15b89f31aaa272a02ac055069907865f78103183906c60fb81e082e30bd422b81b080a71bd4363805282d7013c7608fa8801705c462b81710156329c0b88b85001639540b582590a36130c7ec832b00e20d9a12cc4c31fb234240b882eb06ce0b643da4225933a267c15789a0801705c40058b8483d737a412c400b83d609840b8820f00162c7c6108bc5020e08d435787290ef6088c1128cb8877b39fc359426182e2083c01b81eb00162c7c65d8c21037a39b464383750d6e1c441308cc1131a1e4410e41eb9fee05c60b88f8c83d304d408981ca83ab0bdc22a81b18e8e09720b8c17100163e6a0b8c41b06be13cc0ea816b09863f64314836700e200640118325072e07a40b88b8b167a2d445b882a1036107a6038851b065507561af81e903d607541af8033171a06f459e8fbf16a107ae005835f1cda07ac5c681db07e22de20eac35f03aa07a619c8b8c83ab0ef41af84f300162cf45c68b8b03d206f40ea817903f6125469143bd86be155c27943678a360c341b3822d092508960ea83a1003200841fa851b1b4a158431c84c50386187421b85c5069a106421c831e83ab0e8401180190042146c29e861d0c2a3ee40e1c5a307f60e9c0dbc34d063d05c62618fd9064a18e40ea83a707ae145420485e4828327bc32d89f080170ef411281c302e201bc1d081b71bc205044958c211972321c62b8cbb01f604c401b8209037601cc35b86af0e221bd46898e4501de330400588ed09250ef60a08b84836f08940e18171028206dc61f422582823fda0e1c225028305047c641b780de359c1fc804b12561ffc3c980e3038606da0a0c35f077901fe0a0807e836f359c14181b6877b05c403783bd074207921dec41b1bc22e341de817108362e2c22b8b5112562de4025858703760fac19f831f072e3bcc1ee874e87d706ec2c38b87066a104c78043bd82e20ef46228b60877b106c0b8835b16c2012c495806f0ffe2e240718d6707f20fdc0db83ab03870cfc7e6847b00d60df46e941b78a363854425821d1bad05c60db8171077a1b120dbc1b7077a2f120dbc3eb03860da40b883bd18422e146378f81036e08d20e1c3bd18ae0ef45e283bd18422e1465c820f0ef6070a1f5c3bd1fed05c61de8171187d))) (q (ReplayFast.packedGroup 6 0x49e4f289e709b6278a08fc28d068a0a5c14c8d6c82170bdc0938ab7106e192c55c40d18212034464282f70256183c4ec89f3060e05a44c1811f02162d4a095c3bb19b904a64d48acf1355049e17b8394823b18042d1837306e20fba08dc35f0201045e4f489bf058e2742084cb9919c90346138840e817708944f4402193d2279c4f2865b19ca339c2c38c92802f0a4c05d4011851a0a4c162400b8016004400b84c31fb217dc2548a3b0042073c28a828d0b72003c6c585a28043130c7ec84a90f3203440e78f20802f004428d8e910015004600b81090742002c08b86150c3a008403783f51476168c1d38d770822111409e800b02e60042011c3f907ee393c29e4011823a005c08483a10032008c0088021001628ec28d811b0fe60a6c0e184ab1f31047600b810906d2046c1d082a50f6a1ee415a87d88237005c08483a1003200840058a3b0c3a18540e141098016042469a8219002e146c57f84931476045c30a884b0c7e01bc12c41179b96042600b800b147612ac0848017022e002c255828f14760a1c4468d6700220f7208bc00b0956005c51d8117021308640cf853b054a22340848d66822f005c00584ab147622346b381c5054a058205ec0bd178e310c0978c24817b02f45db8131176903861298c9281ab038406a86630cd2281206ac9d70cb6276205dc29704dd02d614682970349019e033844d08ba325a02ac055131102ce4c189810cb625fa033cc9d08aa325202ac0551326091c4dc402580ce009203fc9d313de195c4fa406780ca280c3258a0080cb199c32a8a0680ab0944124898a804b05044f940178016005c026807f0016005c01e806500aa0092032c299009a0a5c031405582e6002a012c0550016005c012832b015204ac032828b00ce07341c7836d0239019e026803d067e019c0cc897102c625a2032c12b01520134005803d00a202ac03180650336066419f838f01660674047896d12ca25d41da80bb12ed02ce1c780d51012204440c881f04a604fa02ac01700aa002c026807f807a0a447644055802e0134005803d004a01540cd807e80ab002c00b804d00aa146c01280b3024e206c0c980b51b9e35540af40b5802e013402a800b004a375c059c1991036049a02ac00b004a005c01e84ab00aa0edc79280d70166375c40183551a9e008405a40b3843214ec15282ca80ab002c00b803d004a12ac1db8f250532035c02a853b02e9015634882390d11005e02a812901660a4408b8025001600fc147811b04fa068c00e8023002d02ce059800b04fa05520b0c7b50f720ac43d54155822e002c4bc82a502bd046e08b8dd6816704a402a4017801600fc28d84ab1476005c20b8355077e0e0c059411780aa146c005802509560cac51d8219033e14ec09382a5055e05743ae81091ace055411d8303062d04263da87b105761f6207fc9d508be280202ac51b00160094255832b147603fc02a83d502120a1c14781a913360a4c00b841707d625e41aa81a30cf21a14727801d0ac60dc41b98acd02c20642088c11702222714169899c822f25b44b482cf1305004e0098efe821301541ea800b01fe146c01284ab147606841458117002e105c4bc8355044235540848e4f157605b41b9834d1c5e051208bc05501fe035408d4055801609f402a4109822e042417241a981fe375a02ac0ff001600fc0128a3b03420a3c0d18027003a3d0c02a8b2907060f3c6a741a1801603fc0bac979054a0af20b1c2c312d903fe00580250432067c29d82a502c6035407f4163801628ec01284ab0a3606840cf819904320cac0ba82af052606a46b3815502c60c5c027823a835300843d3879f0faa01544038a3682c705d4005802509560abc149832b033e14ec51d851b04320a941708d6702aa0c5c4228acd02c607dc50982df146e09c40d48ad715220aec55242e1860e0b2e08b831a82eb002c10c8025054a14ec0cf817506060abe0058025033e14ec14ac219036f0a942044175822e03fa056c1b702e901fe1458062804b002c01281cd0016009401e804d00c60a640564025804a04a403f40a7814e0a543348657140d01fe28d800b1b9601fc1c08d54852b27fc3298a0280ff01fc0128289051e0354712417593423cfc4d5411b92e2260c165896881c328044ff865f13a901fe03f8291004a04a403f832b004a0bca03fc02502520384012807f05260aba03fc0e1004a01fc00581810766372c14382930172046c4b2896d13021e7c6ee83550efe21d441785b712e9038601281290656009403f80e10016146c0ba816d1b96342c2b18e99052a1204720838104750a56195802500fe038423a82211acd038618380a902560db44b3897b12fe25c42758469187901fe03f829501c20134005803d00fe00941958067067e0b84181802502520cac012807f05e70a6406a836d0d3a3232170c0a902560b84148836c85c30e3c08ec13f12e9038603f8295004a04a403f80250656038406a835906290386054812b12f60a4414a897f12ce0db427582f280ff002c03f803d009a3b2203fc02500fe0c0c09482e100fe372c012800b030205d423f868105120e3c1a680e102360e7c25a811c873f27945d489e081c3299c07042e1804a04a403f839f02ea0a4c170439f80fe372c012847f0d020abe18a80b9023501fe6e58611004a0cac00580a90256) (q (ReplayFast.packedGroup 6 0x2e2c5c8862b0aea2cf43228af700860a045b88217184e280a032cb8b172218ac3228b8d00ca2b6423d8b870ba62ba414682971a962a64529818315c501fe02a8645001e2da2036cd050a050156005809306be19140078c5719722f1465f820f0c56015403f8705196a1144320806d064e0d046538deb0e5a34c446880bf18dd01b60eb8c5700da3d041458bf504f2046454a8163144101fe322800f06be2f140058c57041e32e465f862b163e2c946378217184e26b202accb9001632fc3158c570c8a01940338a6d00aa085c63740659f9618ec0a48e3a80ab08bc5ef8e5d0aa900763c7801b9d123d6a008c2170485003e008800f195a1e32007d00b003a00f4008807f01ae003c30a861d02423db42d18e4f02fa23a418884111f323562007c01d00fe004404c801b001600f40a480a7015a015403284811b3a39ac0078069032a02ec4d3802909c5015604c80b3090203ac02a40b380160524032405580aa02cc6cb8221061902ce06b884f1bca0f643ee400f807a03ac6ce814d001d02b6008801d0132002c0a480ad09020192056c01101d60152053c011003a02640058149014d026604c82970255026601e853b052e0a34068408d955e3d3c418866b0cb22ba2034c06900cd01561aa8802803b25e48058093013200fc008861d0c2a006c005823f0292015404684a9015a00742d1817d1f3102b60e78016811b00fc30e8615015a0a4c00e828f00ca393c04640558126026401f80110c3a185400d80b3003a30642d182b300a902ce01f81210c3a18540058149015a0a4c00e828f0166393c05c8a36815b356c2f780a68133006c005823f00fe324c6608cd90af226e4113835f16ed01fe00880930036002c0a4807f050e35541498065082a02cc04c80cf0b1215dc0808ba281330784067857501322e0203fc01100160524053828d001600440a480a701263554164814100fe10540a2813e811b02e423d8acb069a068200ec1211eda02341c28e2080373b9c0088093015a035417f821b0a7e147430e80b50c2a002c7288cd5099223a413d834d06920df41d1801d00360dda06ac011012614d406a80711ba20c3206ac2ff0022355410d8dc10512057a056c97905fe004410d800b029202b405340bb80ca05a416f80b3930225fc3278984815b0a5c1334067997615bc65f401d9d6a0c92008c0111f7a02b464984a90a7a147c7218219001608fc00e82a719b2019c2bc8cc080cf0a1c033401d802e065400e40ad80160044254853d1f96147c72182191f7a02cc15380bb015a28045018647052627fa05dcc91017615d464340bb9402280c0338647051a27fa059c0ff015a03fc2778c86815b16242bb8cbe812739547fc4055990e00960148c84802f1c1c00b8f4502a9005e4ea824b1371004600b8013001600443208055015a038401180930526009405d80d50a7a049c0598ccb01f1035601e81990a6e3ac400c830c8177004400b80550046024c149800b015a13340ba801301c219042a285410a3e0df40d7812905c6138a011c353004502b600880550016190400b8013052605cc805802584820a3c01282b708f60d3405d8acb09f213dc3f28a76812710640b4841e80ab0bfc0084021809a038c41c40138a4208642a04011a016035400b828d002625e400880550a7a147c28e8021023e11ec1be8ed080ab129425581990a6e352c4468093061900462a086050021004e00b819b002500763028408802715147708541094a12ac1ab851f051a067414b839300260df45ad401780aa005c00e8293015903464118f18815b034400586410052038409382df1421019e4e68a010576270a00ec00b002e190402a829301c2002c10d85451cb2019c0e482b706520072033c9fb069202ea00bc055002e042410d8219033e019a034c589089215d4652400f807a003c758406781a20a34005823f0052102465d86030042038408f810b07c613343f289b0804327ec1a48116802f015400b8108803b10746574017833a039c00b800b0c820a5c146819d004200f40d1801d00d20f8c070806706cd01560b9800b015a0a4c02a81f30432086c147813d022202e209ec64105e204f46498cfb1a022f446418b370af2010c1ff413d824e28dc5084111815a002c3208293051e353413082b7024e28441948a3680ab02b4147800b015a0a4c320813d048201546498127050e044209ec2ff015b02b410d81a5032a0a5c06a8cd51982112409e8a00834b02b410d800b043208fc0d2819b01aa02e46498cfb1a022f442bc822b1371066e10c828d036d042e03f80678336042c03341a5815a067e0cf8294827b275416389c2815b38fc005813d052e090414480d50ede02b209ec5451c7e12ac252800b04c2035400886030bde09040d2412782d20092084c0d501c304240148cc0804315140058e5913f60d2409e89e913ca03844e882930c8200840938f53005233e2070c66301c1069602a8c9307ae019c03f83d307c60c72032c1a500ca27fc3288a02834b27d44f8864f13dd06864f2842713cd06766a580b4833719841754193865a0cca0c8c04b12210176198805c82eb12941bf4167867a0e92055c3051f9d0176018805c801702ac0058f9082c7059c0354161923e2c720aac24d135d0506336865513b504fe14c816c827b27ec1a489a2825700f4146800f049d) (ReplayFast.packedGroup 6 0x3e545b480b5043601e47d88d1517261cdc11941418d461a7c68a873b126608cc5b88b93042e3ec2068c33701a22d24065813f00620b9c5b8413f86d2085c290806717d62e4a068c1210e8a2e4c03384610aea0fd42388ebf124e0342036c0c700d90366182847d0d1a1a4449e828d01b104f629083d081df03340a986e50dce1b6434f80ef000e177a095c1fb182623f415a88c8824f085c0f640b5844608bc1e3408f80ce2e4a031c103057100ae081813901163d6c7c480ee804b09e408c809a8037006c658400380560094702800b000600446228765012611c41b48c8709de08fc1af8b8116762dec5b784611f7500ae0128e050016000c0088c450eca018c2c4809308e20da411f87e514ea11840154063804a01347028003002231140058645016a15dc049847107ea0da411f814b05ee21ec5398255061a14741dc83a7024e00f41a78e4f02420594474808f032e018a093c21d057e295205ac0b51c0900960938025024e321a094c20d006a04646a441278202000c7028011188a2f140018e0505ee02d42bb8ca7045634b4360871104b608345c240e58ba6125c57040b38fca02ca001c1271fde000c42681268007000c23b81270252002c622813f0eca039409e81411722047459e812b04562e241b48b71047e0a945a882a114e1050627983f50615039623b80e4827f049c0148b83027b0d7c093412b88020e3c5a48b8706f6116c5694129824e38041ae8127824e321a072c341145a039472d4127970a37fc0018093198231141fa8c2d02420da4106800b17ea308463782d90fca00d407ccd690d5e0dd2072c3a709820c0c10f82d681b71004049400381b62de407280db00063814005812701262e4c5c88b8b170e11f430d8579089e047c5c1839907522b52072c0db16f2036c0018e050016049c08e8b9317222e2c5c38b8d089e0cd4094809308fa186c0728ac901f20d14519875d1e66057404c87250d1904a65c38335089e2cf4726822b0e6e34546588b50824f2e1406dc35f01b5047e1a08f1c823b15e42c38cd281b7321c70280db023a024c08f8cc10e8a11f430d80f71842049c5fa808b041a00d462b809904f208b420c837901461b2435a8234824f056c0c8411f81ae076441e411d9972381400180db016a002c0498cbb196a33042b9861b01ca2fd4610811d023e1d74799812d18ae026448184950dbe1bd40d9411f996a0d146538399075e2b1208eccbb064e0cbc6538f330239039623e83031ab1036e7028cc1190e036c0498bc5016a32e41158c210e8a03dc1068e2281b7002c0498cbf178a32e430d8df701b6004c61081b118dd036e2b9822b18ae308410481bb027236b2001d00b00060cfc06d80e503b201aa06dc0031c0a04a45bc833f0016049c30d80db023e2e445c58b49167a03e45288b50824f079409341299c0a000c1af8127990e2e140058cb9067e0834049861b01b6047c5fa8c211c522f1208fc33f029e04767d48d4d0131000e001810186be03fa001ce0519820394001834311ba040442e400388fe024c30d8f310016321c65f8cb9194e32ec07c8f9f097215cc0018e59023a0c9c1808c6f12f2389c32183031ee104765fa814f18ae0b4413c8a968007321c5c28ca718422f141068002822f031c0668bf68223114c781410b83a215b2084cd150a4d04061b783b081ff00a45c140eb837e0ef455e40e795a22ccc0c98cde8173013c7178fa9079a0f24456848b017207c2071c4cf0a2503860648c03165d02ee1a08d1a81730d541e486870bfe047418640999fca1512029c03300a5019e0338cb90132019e03380bb0016321c65f85770c8a18ac78a40a7872e12dc191406781ce02ec32280110126002c65f862b014e12140718067017201bc0708a02817302e45e240e3801632fc075806f00b2038c65340a78176039c3228459001632fc31580a700ce03ac03780e113e903ae5c28113178a07a407586e5163e1ac46a88c57041e08d2075c1351d52358c0e540e78176004461f40e3809e0cf418f83d307460e7428c40e19f9618ec300830c81ab1db421640d199960c3205cc1350c82050c5204011802232e404c801181762e14005864500fe18ac00885770176024c17b80b9184231bc08389790c82315c51e8ab902422fd413c8287153102e6320824503ba089c11e8a78802302ec64380bb170a02ec00580e30022143449580d500fe18ac3228c6f163e0aa405c821b18ae03446538b7d01c232d2071c0bb1fed035605d807f0c560044322800b190e019c286892b1dbe31bc62b8ff7170a0aa406880d501c324ac58f8c5700663ecc5fa8053184103566538b1f16fa32d2068cdd90eba308416c82230c8204b41528107046e048451440cf8aea11543158430817701fc2ba862b0c8a002c78a40b9984e29b203fc00b197e0156005876a80a709e40fd82050542040c46286df00a61b6a008c055197202e400885770c5601543228bc5001e08ac62b807f0aa9004602a8011190d02e602a80b5801632fa059c23f137102b6117843d05dd015602a809986be2e2a032c6590c960b7202ac00b0ed60154032835f01322cf2053c64115b102661158575114201fe3b987131cf90196008884c80ab19140078f8c802301545c280550016024c322800f00fe2e2c5c884550aea019404c81d705fe2354008826e8133)))) (q (q (ReplayFast.packedGroup 6 0x1546468ccd04560f9429340558092051c5bc80d1024a2e2a024c04900ea380c0058369047e1f940a38055060e11a4539405588de26d2024c1471c06118c0388c89198a0da40418c708003000402a8e0280030d7c7018011001a2da400080ff0682013427980311726019c1b4832116e212dc11781fb028900c60068e0301fe0d04026813d01462e2c0628b708003000405681e4800300340248b9308ce2e3407f804d0eca0cfc5c581350c56029c0e080310e961d3c3a986ef0ee21d2436185511aa6139426b84e1001200040c58189059e19ba053c73f0e6e1dc434980a6815b380c0248b93171a051c00580d1015a12140528b8a815b1ce46988e0306d20bbc5b84049971a07940068e0301fe051c0518b71015a03443b28049171607cc2fa40d18e321fe45c340ad9c06028c5b8822f0e7e1cdc3b88d150aaa34dc314812d026a1e8c5c54049811e380a008c35f00222d84006800300921c140304049812601247018067001a000c0058b8b01b22e1a030ce0300162e442b88b8c8093024c701800d0006002c5b48b910a4a15c42ba8f7f16922e345c98279027e36d45b8837916a20bbc365805a8023047c5b08093001a02b4701806100060d040088f410e0a2da45c58b8716922e4c5a8844f08fa012456440ad9c06002c5c88061001a02b41db8103020902b65c58b87089e040c5b8800d1c06000c5c58b69001602b406841039c06003400180a3028101860498e03001600340018b6917062e445c581030e0a02fc5c3806116e237ac7b482ee82070034701800300162e445c682291cde12e4399873106121a643a68b7102062e4c5a884551eb5047e07f814316c2047c00641459c06002c5b48b7104222e420a1cb6101260034701800306d21494082ce0300162e445b48b8d16e22d247bf8b5103f608bc108817904f2041479a84d9169904fe701800d0006085c76c413d86420a7c18f41318376104a053c551014e10ca095c029195d04760e4803d042a0a2c3f0410585de1bc41324103842e3b546de8495036a07ba080c457001a149c09a822b0d821afc3b8874d0aa6153421740838376020a006c35d001903d615086e0801b003408040ef8ab20c32041c17903ea3bb2006c00d1f3501c6661845718810036700800d048a020c038800b0ed615e4059408380e23804005800d048a3bc2038ce0100e2020c006824500ea002c1af8b91171a0ce479784cb16d1020e038835f167a13cc0778b8b001a2e340df833900160474122897901060fa40b88b60810703bc5c5800d171a06fc19c800b023a09144bc81db07d22da40ea8b930c3611f407a834d01062e1a07ac04f1e622d2413c870d03d503be1b4809280e33804279852100e207141168529160103b617b8e82819f0bdc09440c583f617d205cc2a1025e33b435d8d570012001c076400f9f7a186c00740a38c3604f204dc52107ea048475f8d330d420e1430a80c48107113c522407987ea01e47b783890105025e01f827d0355023e30d8ea108f215047708419091a025a041cd5f1b050036006884c80bf01bc1fa8083071a1f02006c00d1f350126045803904f2040c2d286db0d8e028c1e0809a8063115c6f6400d86be00340058104801b0d6c024835f17122e440068b6100b237f45c18b8f00622e3419c8571011e2e2c22b836b0e72033c3778b930c3604f45b8805f1f3e164424a844316d1017e5c6833916c22e442b88b8b08ae0dac39d869f170e0d34066848f141a017c074803f16d1023e03783f502d609cc1864031972200346fe8b8f00b22e0c037803100ce2e4c047833d09123e7c1c380b8811f00345b08b87172237f45c7803100ce2e4c30d8fbd16d200cc5c58b5108ae04c407e80ee80632d846fe8b8f00b22e0c03783f51b220c345c38337019a00c42ba8b930c3636d46d4826b024500c602c8b831b221c645b08dfd171e04fc5b8836b0e721d0469886eb00622e4c17c828502b100c630d846f1f7a3f7456b8b6901ee04aa006cb91011e2e342b8835d171e050c5c5814516a203d45c18403008a282c5a4872d0062022c00681771efa2dc40d384a7029103d65a8892f1bb21d7417f8b71044604b46ad8b4901160a8407a86df0ee234f44508d1702932e4c2c88b68828b2e440478b8d0ae2050c5c58339170e0d340a28b831cc612e45be862911222e4c111847d060a377a0a2cfa90b4238ba0a1ce410f822e0c3148e62811f041476f808f170e372437c814180222e4a047c3370a1a2dc45b48b511a3e1c04397808f1716004406cc44f01a32e4c30d80d8811f390438a8f13170501261ad835f009101e62368e7480932e2459e8b91008601e45b0808f171a0ce42b884df17160fd4068835d03820dac5c78b930e3236d421b87d10091034639b8d151b0e2d42047cb6100522e0c021835d171e04fc5b889330d7a345434f8737011e2e1c19e87eb05022da2047c3370bbe3e840198b9316d2186c7de407980522e0c59e8043172204140688b8708f6023c5c683390ae2126c5a4803102822da405a859100f22e4c68a873704fe36dc5c54141972215c419c80291706010c0de8d3f120e1a8c34f812d1a2a1cec151807912660dac5c5822316e2115410b81ed172624f45b3408f8df2059c04740d1866e03445c6814101ee04845a88b49011600c40658dfb05ce120a0a0c0430282) (q (ReplayFast.packedGroup 6 0x26e25480c28037036c04d8011001a006c10080b88137003404d8f26814b313400881931ad5026e70283690146003c1d9848500360554052900a80c30d8c0824021822a298200dc00d1a56003e06d800e8033083455e400f8042051c03a800d0032381404d802902aa3e7401781a5001e21440308df703523e3c0908745024a006c80541a9813600ae0aa801d981e0492007c14700ea3e7404d81551c0a00640d283b30436003c0ca802b1f1e04847d8900b08a2007409241a5844608bc0c5c76f0021026e010800d01363e7447086bb0d623e7401783750249026e0a38075001a006401085470766026c4288e050126086c2548fbd08e21fac30a861b11d214fc1dc83a7068d00860a380750041060e1b08e32816f083c05b40a58c8a02920b6c1071e11020e14c808281cb086469340d78846019a05bc035016d02962a380a481370d8c1d9834d032a3e74014809b1f1e048409283651c660da435081891aaa041c512409b805601f6111822f00221dbc70b4021801a00640108547000609a470b40218032000c010800307660d1475c4061837e0cec35c402b81961b3a00cc093001a34ac072802b001a048400c81a3008631342a7820b041206e47198ae50e8a15dc805401981ca00ac0068019189a2c9470b81210e8a026c020c0672015006609080190e8a3e74805852500cd006662681211f3a00ec0eb80d7112a206c7b6838b0032010417f806102da101c096830d101a01f2072c02b076600340728051032a0d340c581831a55062e0c58b4683070ecc0288195189a2c9470b809b1c1200bc0de89070306049204dc011042e026a072c00d1a5600ac07281a380063e72072c00d189a3e7409083b301ae3d5c04180e50a4a048406b8f57022f019c7f640e59c1212bc8058e330ade0392041c28d1d4a02c2015c02b034631347c78f9d0196045c42840558106251c02a41a3801a00ac0d0c0031a55067e10b82ac80fb07fc03e8010833b00dc5314025806e0092015cc4d001a385c08d81251f1e06740518369201600ac0aa419d824a083c00881890e3a23420cdc36502c906667c08055045e0e6a0cbc2f5040e095a0a2c2f504ad045e019804303722d6205cc12501720042070c11701c205120cacff1159504d609a85271ac63ab20c9c12f024903f61158d2d1b12159a050c0c9014102e607e80b882f705ec10a8ef681cf39bc2028d9480bb0174715402b88a200aa02ec7350d5a0172000c00101cd038600080e083230004101418b8002098a0c4c00105b10456000811483070004526417d800233f20bcc00119f105d60008ba282e700045b1417180022d520b5c001174905a60008c0882cb000467b4163800231920afc00119c105760008cf082b700045984155800232e20a9c0011789053e0008cb4829b00045f4414b8002301a0a4c001181505160008b04828700045a541418002303209fc00117b904f60008cbe826f000467a4133800233ba098c00119fd04ae0008c4a824b0004610411f80022f5a085c001186504160008c2e8207000461a41018002326207fc00119e503660008c4881ab000463d40d1800231fa062c001190102f60008ce2816b000460040ad80022cd2054c00118a5029e0008c66810700045894071800230e202ac001189d01260008be4806300045b5401b88a2006a014c001196d00460008c6e801b2e14000c35f00920d7c049800d015a09140018579002200c41a180011c06002c59e8b6100de12640148b8b1706115c5168fa9072e0e8c25b839d1f3e2e4c31580d4806307940188055001a02a4495801116f215e40148b8306823ea425b80a7002200340148b83145a380c0e283f7075501560188e03001a02a4495801106d22de45b88579044e00a45c183411f5212dc02a4031801a02a4495803080230d7c024835f002202b404180a91f4600a42bc8245001a2e345c18765067e2e2c7d484b700e2029e5b8822700ab3bbc02a87730e26029a038c457048a01c45b483e903762d4417a825d0e1e3c0a056c00d015224ac5bc40a980022cf2041c001001a0f14001407192f2380a008c35f010600441228071001a000c2bc8b8d01a21cfc38880a78af2380c4bc8136810700441228071001a000c2bc8b69171a04c4068407180620032008c0111099018617f8d5880230034495842500030d7c701800b17220d7c0068001002202ec07f401180220d7c038401181060184008800d191a04ac2bc8765067e0404666407181060184008857100e1020e1af808280f70da4059406186be380c000800d039200f407f80610682042c14c8a3480c30034701801101fe013400080b50392051c03080830eca0cfc75e8b8b1aba115c09a80c100f61b0435f87710dd2054c45080a90b222e4a041ce03171a01840088001016a051c06887371a2a01ec0978b5080230d7c008403180062d82008c0ff16c200040b9800c80030d7c024809306be00042bc8b7916d200042ba857100222e340188b9280030d7c00080499c06002c5c8400186be01240008011028e01d45b48b790456020c17a8207017a3a1a041c00d00521d9417a82071d0e04bc60f4071801a03fc3b2833f01050126279835f000200440068b6901fe01241a0807101072de40808b8a80e3003402683411c06000403a800b06d21f9419084b700ab04cc0a240498092) (ReplayFast.packedGroup 6 0x112c239814f08f211b480581551e720492013c00d024a0154002801100ca021c0138363005201a406e80b080d3003413b8069189a01ae17e8e1680d3003c495800309f60bd4006820d01f6060402386b70d5e1c8c68982dd05aa35bc305829d02aa3d841b48e2c80cb00ec0574055801e24ac4284005801e24ac428813d00aa00347f68227001a07e42bb805b05f6096c38586b11a62349400289b680b70034007892b034101560498e051b6a0034007892b000634ac0ee819302790136626895d0279010e0058182805701a4005802b02ca15fc080402b8b0a15ec647400f801e054a010c92510a1007e5fe80b5001612fa00ec4a9012d00660dc8196802b0ff42ff830c801f00340078f9d002a00841b18105001e007c428804300521aec358897d017213ea00ac021020a385c03f8547001e007c00a80791ca900567c1800f002a27ec704834900fe151c25c82cc802b0d8c7938e1700420414007801f1e1a01fc1c48d7901ee007448d80bf00322c94008400f818604f472a802b004204141db80df001e0bb47d98df71f22049427d8e170972350c05280fb025e1aec10b852108561b6419380f1002a23e2015c021020a0edc06f800f05da072403583271bee3e44073817b0021003e03f8105001e000c7c7885109f60edc1158f911a3a1aec358802b009303ec092402b80ea030c03f83b71f2224340088047189a39ac6fb80fd0055011e01b8e9e803f3e7470c81250f1e1aec358804d003e38647ce81250f1e1aec3588047005e0dd4054401f9c323e74092878f0d7e1ba435d8d311caa011c082801f001e01d402a804902de0d940cc807102c6028c0f480a680ab38647ce81250f1e1aec358804d841e041c55e4047808e38647ce8e170ede1e34111829d1a5e1aec36c81250272041c0784047824a38647ce878f02721aec36c816d002100860078f8e803f007c0618021199e30ac3c786bb0d620d940838cd7157a14840f9820f0a822bac6304021803e030c6678c7718561e3c09c86bb0db205b200fc0c3164d007621b8c18801f003c01a801d00fe011c104801f1a56043403986af1a2a34b47c1401f801e34ac00e8047041201fc00f8105001e00d408680730d5e34547ce87650041011e02680471899013600e800f1a5604340268f91121a0042026c10d00fe007400f8105001e00d47ce80110eca07e44a18020808f00741b28245018601d4015c4cb1c65008627d852702a90076061813d003a003c695401d9c2e003c01a809110a200ac626804d1f22011c00e80110042148410b810d0d6e1abc37a87231a2a34741118b15024e05dc14e820f04f206346d082da809b00ac626801f1f3a0434082876502aa0134357877b02490136007803501220082015c01f1f3a072401e81a5021a041401a802b1f22347435d86b10e420d8c039802904021644008900b05f2084a015c01f1f3a04340828035009a0cfc3b2802b02aa00446d38201128500ae08e8d5c803f007c01586af1a2a010e03f88e110a100ae00f800f09f602e4428401f80fe007c6268b250022003c27d80c7006a02441b28e33042e008402186af0d66345434f8d2f1b3e015a00fc01f1bee3b9c70b401f801e13ec03f807d018e010c01a8d2f0d9e1b0435e87710d3e015c27b84e50aa500761178d2917bd00667c08054801f003c7478e1706c6007400c806500523e440b3802a803b019400e8065003e1acc35e8d2f00fe06940ce8c4c803f04943638019018600d40458077064e00a40aa847b003e10d480580cf189a09e4012805b01820de42f683f2819f01fc00c81a51236033c4284077806a0194021808b0d2e09d40bb872f00fe00640618313005205540cf843500ed067e5928f2f0022067c428407789a201dc62683751236214200cc0190446019401a8e1700fe08ac1178df710a200440d28b15189a05dc0de819d041e09e43ac401986ca006442a407f818604f200cc07f00320d8c704802900ca34bc36087710d761ac408c8abd040221440088369014605547bd900a8033019403f88e10d761ac408c8018819f15dc06740659f3a385c005813d020a000c03281d31f21019670b810503563134107827900061c146fb800b061e12e40328e6f064e239417484cd14ba085c12f8011045e29ba032cdf709720c3c10782790232385c005872d0e6634c4390877105de3954008847b0146085c805856f099a15440328a688357248c00141a985420804288419382aa004477a812482fb31347c881b9008a063a09fc0cb027d03b62bb80ec826b095c0c2822303bd04ce1b28109801638ca082c14f001f003c061c00b1c0902ee7c888971f1d02ce001815a80f70d8c099400f801e04f200dc36502f9003e00784fb1bfa38cc0598f8f0036214411580c31f3a151c03a800d021a041401480bb1bee15cc09a807b02a902ee086803510a202ec7c88d2d121a1aec00886b10bb2288c03940bb81763134052820906d201cc0aa81090d5d04161d9840106f60e3c12089b28167381408280c30036151c03a8f9d001a064c0d48df70ae6132c05941a98bb202ec008826d1f21064e01d822b189a00dc1048113032601cc6fb86b70ae60f820c9c209006e08ac17a811300e61adc35787111a2a095c69681b51ce63e42082c01b10a1030e006800f09f6006c42888e10d761ac405cc20d1951))) (q (q (ReplayFast.packedGroup 6 0x3dc0fe80f48003003c49580110696000409281551c0a002c049814f1f3a032c6bd8e5301aa3b34051893d1cce32ca00ac155002a006c007801112560d34017814f01763e7201dc8971f2100be00780271c5e3ea46ec875d050603ba00ac00f1c0a086c492815501263b7c2548ea100ce040c095801518f1006e6fb800f007e381410d800b002224ac268834d091e1334003800f1c0a002c2688011091e053c4958f9d06760554049812100360ebc7d880bd0262020c0f3401b801e381400584d10022123c0a7892b1f3a0cec0aa809302420ebc7d880831586395c6594011801a04cc00780110eba04b46ec8223125e0034017811b003600ec1008157024900ee0078047002100be00382ff001a356c72a401b801a047c08d81a902990046006801100f6003c4958f9d002202f4022810b000e006c01d800d005e3ecc0a481190116014c04480c4802300347c1800f12563e74008803b1a8e37da00dc011001a066c007801b007624ac7ce8dfd1a8e057a00dc01b001900ee702813d189a003c00683630022001c004892b1f3a00f46638cab007635fc0d3815c807b003c10d8007001224ac7ce808f1f2205546fb81a7201500ee10d8007038e36f2008c0070022381476f8c4c802337f40038009001a0044614806702061be40304011800e00340088e531caa3ecc7c74011801a37f442a800f0a1a004200ac00f001a24ac7ce8187002900e60048066806f009c32185ff0a5d00d6013849900cd00ce070813e805b0024003402780de003a00ac201195100260078027001201bc01680150c7900b63e08092804f00940138e410bf604ec23b8e1e804f11dc09d8dc70125002602f8008803b02b400c812b0007007400140218166056c00ec92b001d00660a38007801a006400382010021001e00c8007189a0834010401980323e7401784fb003a043455e86b3004a0de4363809d0249008600780211c0900767c78007189a13ec00c8f9d018604f4007801d10a201646fe8f911c66013c4928011040232a43578d13004e088c042812d02da0492013cf350249007627d80191f3a00bc0038c4d041a02e435b87111c2e14b4016803b003a012200cc0c3000e13ec00c8f8f189a01ac089800f12562144106813d002206246f187031a7a1b7435b807301e6049200cc4fb001e24ac4288007189a00f4061813d004a0de408680351c2e14b401682f5041a04a403980190ae61adc359900b1bee34f436385d9095207440088f3703c602840a74009808600a2003c00d1caa003c003885112563e74019802506f213ec006820f022632a435b86b30d6a34f434f86e900123e3c1c4814f035a3e44013878b025a3dac80580a31c09009e008818918250026107806d1951001e0038f8f004a13ec0498207001a044c01b80730d6a1ba43578d130d6e1c4417a82450302003c1c483850716053c092811102aa00240138159019a3e7448c82230f0601241b480d31db638ca013c3f5001a044c122844b08ca111c8058d090c6a18dc2d1804d00220da4406817f1c590026006811102aa0fd4096816d07860042003c20709f600941bc8039021e001c7ce8009018203240a7800d00e61adc35986f50d8e02dc0da81bb1b3637da004c0071f3a09e4087809f0d8e1b9c007804b05ea3a9c0a8400784f2043c01c82070372031c003809f030a1b2400486a900ad001e06386f30dea1b243558f87000e063a012c005001900662bf8577021204f2002c0250032009c42880051f3a00bc024c01103f204940c480f8804b0064008802710a2089c03f40199c0a0064092401d837206fc626801d1bed0066049800b027a009c42880051f3a003c00c8df715ea15cc0df8f91009e009c42880051f3a00bc007820d06ea1adc38881ea8033009c00c84fb020e21440028f9d005e08341ba86b70d5e1acc38886f51a261b1c02481211f1e022c462829d0f1a31340dc802504f204d406582f7029e12248054049804e2144106801909f6002c09e80051f3a3f24032900b01da313200cc02710a2012400c4047925e0042013ce05000a3e74017800f024a14340c481070022080403986b70d5e34f46898f62803308340028f9d005e003c55e86b70d5e1acc388872b0d3e37f4084813d004e00ec626801905ea088c12e8dd90ae615dc2a58f9102fa37dc8058045035a21240608319029e0c9c04a403b828a00b6084813d005a38ca013cdfd021204f471980051f3a2af435b87110372313417a802704b600b611182270315009e6fe8e33000a3e740dc8c4d037e37dc2548109027a2af4359869f0d6e34f4122802f0aee402c0168545043200446928009004e053c2448e54805b186c04940279f3a003c1d981ad106605841938195009e1d9c77840058186024c007892b000613ec092800f009601bc4958003004e048c01d805505ea01c4702800501ee00340aa82fd041a313401b80470d6e1abc35a86f51a261ba46b781111d9e3ce4043814f0182402c016848900d206ec6fb4071800a0da47024005800a0042034c1771b0238d2013c0270019019610c8968804f0154013800f1256000c00284fb027a00447c782f500ca313403485810ae638cc2ec8df680d304a4111876f1c0901960138f8f04f2024c02a800f1256000c27d82f5041a009c08a8f8f006a01cc35b872305ba182c35a86e90842) (ReplayFast.packedGroup 5 0xfc17b89d50c3600e401740018c3600fc0a78001052600bc0038009002a035c5c58055004203fc106800e8003002c000861b0c2a0074003828d002e00f41b4809b0036002c01f80d705ee04dc02a8c5b0aee38e200bc61b00161854000801d000e0a5c00b803e803b053c7498027002b00740b5804b0029009e01f82f7005602345568ab50c7611942e9800901b1000630d80010036019c000c4150c3600240138369005e013429c800100c228fc50b401599aa05ac00a800f82320172003c00b001e186c016800708fa00dc343402d801e186c00180091ef1003e005800f008200240138369005e013428e8001008e268429b80e28037045c0b5400f8016003c00d80090081006e026802f007e275400d81750aee05aa00dc04d005e000c51f812312e1003e001806508fa11e40a7805900a2003c02f8a3f12ca019423c840b038a002c01e804300360f9c01640658c36000c0058687006e00240918fdc80c3002402fc01902e5014602880e8803f014400f402d805a3e7201ac00b00690176075803e801f0ecc007405b95ea00fa010c00900410166029800680571914015405780063e3a02ac003029500ce0018142802b000c0a0401180220c92007c00300a200ca001c0071c0a000c00480672016024c09087448007000c04940058022003c1e583248007006400280031f21001600a83b30009005602d80148007001c0498003000b01640124003800a000c7ce8331061e0ecc00483471c0a01040908c2d0c360fe407282ab04fa0b02006c00900aa2e2a002c09300ae37f4719800902aa04840018f9d00161d1409e800d201600145be80598712053a02bc03f00063e7462681b9061e0d244fd801f1bee015c005813d15ea003202bc3db1c6501560048e18800300040c840538002068a013c02706a1013e000809880570004015404d80021992025c0011fd5003e7d4800e809338bc007404780023bc40074045804e0e4a021cdd9001d00fe0008850807b000411e402f80020c1a016c04b001d007e00081da803702040074011809e003a000c02d1c0a024c00680010c36045a000c00100823812000c0070002024c2f580aa8003003c0008011125600561a6802e80030054626800f125600440aa8e050016024c0a78f9d0002001c09e8df71f2204846bd8b7d01823d5c8054001801e05540928e0500160044049814f12563e74000816902f232bc04580451c562df43968cd5094e028c0684001801e055470280110016053c4958f9d037a000405e805d029100060078155024a38140088093029e14b4006892b1f3a000400f80b51c5635ec5be8735018205040518f57029a)) (q (ReplayFast.packedGroup 3 0x19c27d847d003500060008005000e000c004850b0a0a3b441ef862700220f9c02c400981ae000c02b900b004a01642f48627029e012401d40059bee0004001803f001600140ba803302e615cc0b8806316e2004c7f18c11006206ec13c8a43003e014a002c0d7001637dc21180010012370c00780151c4e3cac2f084b109160094002813d00b2016c7c84015894a12ac00a859f008900560118f3a801f108c0204009801600040a780150012003c2cb85e31e55003e0058003001e005c1498f2a802f167c1fc8390801f002c001868d0046190c11884188013002c0278e271e560a4c4a940018c36402c00080350056) (ReplayFast.packedGroup 0 0xdb0052381400c8001001a13ea000c0010846))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24017 : (runProg 6 (evenMask 217) (s24017,get4 s24017 0) p24017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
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
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h77 h92 h94 h98 h103 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u89 := (R u92 (R u91 Z1378 91) 92)
  have u95 := (R u92 (R u91 Z1379 91) 92)
  have u83 := (R u92 (R u91 Z1380 91) 92)
  have u75 := (R u92 (R u91 Z1381 91) 92)
  have u123 := (R u92 (R u91 Z1382 91) 92)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z1103 30),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2329,(R Z7257 u104 104),Z2329,Z2329⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4416,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1371 27),(R Z5594 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2482 u104 104),(R Z7610 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3302⟩,⟨⟨Z676,Z4590,Z676,Z676⟩,⟨(R u92 Z1650 92),Z6749,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2676,Z7851,Z2676,Z2676⟩,Z3521⟩,⟨⟨Z883,(R (R Z4765 u8 8) u72 72),Z883,Z883⟩,⟨Z2144,(R Z6980 u70 70),Z2144,Z2144⟩,Z2875,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4176 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5126,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7354 u34 34) u77 77) u98 98) u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3206 u94 94)⟩,⟨⟨Z483,Z4466,Z483,Z483⟩,⟨(R u30 Z1455 30),(R Z5668 u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2568,Z7676,Z2568,Z2568⟩,Z3341⟩,⟨⟨Z710,Z4642,Z710,Z710⟩,⟨(R Z1814 u103 103),(R (R Z6841 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u101 Z2736 101),Z3599⟩,⟨⟨Z928,(R (R Z4802 u8 8) u72 72),Z928,Z928⟩,⟨Z2197,(R (R Z7012 u70 70) u104 104),Z2197,Z2197⟩,(R u121 Z2942 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4264,Z88,Z88⟩,⟨(R (R Z1199 u83 83) u95 95),(R Z5309 u120 120),(R (R Z1199 u83 83) u95 95),(R (R Z1199 u83 83) u95 95)⟩,⟨Z2427,(R (R Z7446 u34 34) u98 98),Z2427,Z2427⟩,(R (R Z3262 u95 95) u123 123)⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨(R u30 Z1510 30),(R Z5757 u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2623,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2623,Z2623⟩,Z3388⟩,⟨⟨(R (R (R Z773 u75 75) u77 77) u95 95),Z4692,(R (R (R Z773 u75 75) u77 77) u95 95),(R (R (R Z773 u75 75) u77 77) u95 95)⟩,⟨Z1854,(R Z6898 u70 70),Z1854,Z1854⟩,(R (R Z2803 u102 102) u120 120),Z3696⟩,⟨⟨(R Z1011 u28 28),(R (R Z4831 u8 8) u72 72),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z2238,(R (R Z7108 u34 34) u98 98),Z2238,Z2238⟩,(R u121 Z2978 121),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4320,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1229,Z5443,Z1229,Z1229⟩,⟨Z2452,(R (R Z7529 u34 34) u98 98),Z2452,Z2452⟩,Z3278⟩,⟨⟨(R u92 Z607 92),Z4542,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u27 Z1558 27),(R Z5857 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2655,(R Z7773 u104 104),Z2655,Z2655⟩,Z3449⟩,⟨⟨Z809,Z4730,Z809,Z809⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R (R Z6936 u34 34) u70 70) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R (R Z2855 u103 103) u120 120),Z3784⟩,⟨⟨(R Z1063 u5 5),(R (R Z4862 u8 8) u72 72),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2264,Z7197,Z2264,Z2264⟩,Z3090,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4130,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1107,(R (R Z4903 u8 8) u72 72),Z1107,Z1107⟩,⟨Z2358,(R Z7268 u104 104),Z2358,Z2358⟩,Z3155⟩,⟨⟨(R u1 Z408 1),Z4430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u91 Z1422 91) 92),Z5601,(R u92 (R u91 Z1422 91) 92),(R u92 (R u91 Z1422 91) 92)⟩,⟨(R u57 Z2490 57),(R (R Z7645 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3312 u120 120)⟩,⟨⟨Z680,(R Z4606 u120 120),Z680,Z680⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6760,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2683,Z3545⟩,⟨⟨Z906,(R (R Z4784 u8 8) u72 72),Z906,Z906⟩,⟨Z2156,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2156,Z2156⟩,Z2879,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z2392,(R (R (R Z7359 u34 34) u77 77) u98 98),Z2392,Z2392⟩,Z3211⟩,⟨⟨Z497,Z4474,Z497,Z497⟩,⟨(R (R (R (R Z1496 u77 77) u89 89) u94 94) u95 95),Z5711,(R (R (R (R Z1496 u77 77) u89 89) u94 94) u95 95),(R (R (R (R Z1496 u77 77) u89 89) u94 94) u95 95)⟩,⟨Z2580,(R (R Z7734 u34 34) u98 98),Z2580,Z2580⟩,Z3355⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z4660 u120 120),(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1823,(R Z6848 u104 104),Z1823,Z1823⟩,(R u101 Z2745 101),Z3620⟩,⟨⟨Z933,(R (R Z4810 u8 8) u72 72),Z933,Z933⟩,⟨(R Z2217 u123 123),(R Z7022 u70 70),(R Z2217 u123 123),(R Z2217 u123 123)⟩,(R u57 Z2948 57),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4274,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,(R Z5378 u120 120),Z1205,Z1205⟩,⟨(R Z2434 u103 103),(R Z7464 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3266⟩,⟨⟨Z578,Z4518,Z578,Z578⟩,⟨(R u30 Z1514 30),(R Z5770 u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2642 u83 83) u123 123),(R (R Z7755 u34 34) u98 98),(R (R Z2642 u83 83) u123 123),(R (R Z2642 u83 83) u123 123)⟩,Z3417⟩,⟨⟨Z778,Z4700,Z778,Z778⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R Z6907 u34 34) u70 70) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2811,Z3750⟩,⟨⟨Z1027,(R (R Z4839 u8 8) u72 72),Z1027,Z1027⟩,⟨Z2250,(R (R Z7133 u34 34) u98 98),Z2250,Z2250⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4332,Z191,Z191⟩,⟨(R (R Z1250 u72 72) u120 120),Z5489,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2456,(R (R Z7568 u34 34) u98 98),Z2456,Z2456⟩,Z3282⟩,⟨⟨(R Z613 u75 75),Z4550,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u27 Z1566 27),(R Z5870 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2659,(R Z7798 u104 104),Z2659,Z2659⟩,Z3472⟩,⟨⟨Z819,(R (R Z4753 u8 8) u72 72),Z819,Z819⟩,⟨Z2028,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2028,Z2028⟩,Z2861,Z3820⟩,⟨⟨Z1070,(R (R Z4866 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2269,(R Z7219 u104 104),Z2269,Z2269⟩,Z3095,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5084 u120 120),Z1114,Z1114⟩,⟨Z2367,Z7283,Z2367,Z2367⟩,Z3186⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨(R u92 (R u91 Z1426 91) 92),(R Z5634 u120 120),(R u92 (R u91 Z1426 91) 92),(R u92 (R u91 Z1426 91) 92)⟩,⟨(R u121 Z2529 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3316 u120 120)⟩,⟨⟨Z684,Z4614,Z684,Z684⟩,⟨Z1773,(R (R Z6796 u34 34) u98 98),Z1773,Z1773⟩,Z2693,Z3550⟩,⟨⟨Z910,(R (R Z4793 u8 8) u72 72),Z910,Z910⟩,⟨(R Z2167 u98 98),(R (R (R Z6999 u34 34) u70 70) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u57 Z2916 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4222,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7372 u77 77) u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3236⟩,⟨⟨Z508,Z4482,Z508,Z508⟩,⟨(R u30 Z1502 30),Z5736,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2591 u98 98),(R (R Z7739 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3373⟩,⟨⟨Z728,Z4668,Z728,Z728⟩,⟨Z1827,(R Z6858 u104 104),Z1827,Z1827⟩,Z2766,Z3647⟩,⟨⟨(R u27 Z945 27),(R (R Z4816 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2222 u75 75) u123 123),Z7038,(R (R Z2222 u75 75) u123 123),(R (R Z2222 u75 75) u123 123)⟩,(R u57 Z2952 57),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨Z1214,(R Z5412 u120 120),Z1214,Z1214⟩,⟨Z2441,(R (R Z7502 u34 34) u98 98),Z2441,Z2441⟩,Z3270⟩,⟨⟨(R Z589 u28 28),Z4526,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1519 30),(R Z5783 u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2647,(R (R Z7763 u34 34) u98 98),Z2647,Z2647⟩,Z3433⟩,⟨⟨(R Z798 u8 8),(R Z4712 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z6922 u34 34) u70 70) u77 77) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2827 u39 39) u53 53),Z3756⟩,⟨⟨Z1031,(R (R Z4849 u8 8) u72 72),Z1031,Z1031⟩,⟨Z2254,Z7169,Z2254,Z2254⟩,Z3052,(R (R (R Z4034 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4368,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5528 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2465,(R (R Z7590 u34 34) u98 98),Z2465,Z2465⟩,Z3288⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4564,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1606,(R Z6714 u70 70),Z1606,Z1606⟩,⟨Z2663,(R Z7807 u104 104),Z2663,Z2663⟩,Z3491⟩,⟨⟨(R Z827 u72 72),(R (R Z4757 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u121 Z2096 121),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2865,Z3824⟩,⟨⟨Z1094,(R (R Z4886 u8 8) u72 72),Z1094,Z1094⟩,⟨Z2274,Z7234,Z2274,Z2274⟩,Z3105,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5115,Z1128,Z1128⟩,⟨(R Z2376 u102 102),(R Z7303 u77 77),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3196⟩,⟨⟨Z478,(R Z4454 u120 120),Z478,Z478⟩,⟨(R u92 (R u91 Z1430 91) 92),(R Z5649 u120 120),(R u92 (R u91 Z1430 91) 92),(R u92 (R u91 Z1430 91) 92)⟩,⟨(R Z2562 u34 34),(R Z7663 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3326⟩,⟨⟨(R u30 Z688 30),Z4630,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6819 u34 34) u98 98),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2699 u120 120),Z3570⟩,⟨⟨Z922,(R (R Z4798 u8 8) u72 72),Z922,Z922⟩,⟨Z2175,(R Z7008 u70 70),Z2175,Z2175⟩,(R u121 Z2932 121),Z3891⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,(R Z5179 u120 120),Z1190,Z1190⟩,⟨Z2414,(R Z7403 u104 104),Z2414,Z2414⟩,Z3251⟩,⟨⟨(R u27 Z518 27),(R Z4500 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1506 30),(R Z5749 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2600,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2600,Z2600⟩,Z3382⟩,⟨⟨Z739,(R Z4678 u120 120),Z739,Z739⟩,⟨Z1837,(R (R Z6885 u70 70) u77 77),Z1837,Z1837⟩,Z2788,Z3690⟩,⟨⟨Z1001,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1001,Z1001⟩,⟨Z2229,(R Z7074 u104 104),Z2229,Z2229⟩,(R u121 Z2973 121),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4304,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1224 u8 8),Z5432,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2445,(R (R Z7525 u34 34) u98 98),Z2445,Z2445⟩,Z3274⟩,⟨⟨(R u92 Z603 92),Z4534,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1524 30),(R Z5849 u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2651,(R (R Z7768 u34 34) u98 98),Z2651,Z2651⟩,Z3443⟩,⟨⟨(R Z803 u8 8),(R Z4720 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6926 u70 70) u77 77),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,Z2845,Z3763⟩,⟨⟨(R u92 Z1035 92),(R (R Z4857 u8 8) u72 72),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2260,(R Z7182 u77 77),Z2260,Z2260⟩,(R Z3075 u28 28),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4400,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u30 Z1324 30),(R Z5583 u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2473,(R (R Z7596 u34 34) u98 98),Z2473,Z2473⟩,Z3294⟩,⟨⟨Z672,Z4578,Z672,Z672⟩,⟨(R u30 Z1622 30),(R Z6725 u70 70),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2667,(R Z7813 u104 104),Z2667,Z2667⟩,Z3509⟩,⟨⟨(R u1 Z836 1),(R (R Z4761 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z2117,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2117,Z2117⟩,Z2869,Z3830⟩,⟨⟨Z1098,(R (R Z4891 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u101 Z2310 101),(R (R Z7251 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1104 30),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2341,(R Z7265 u104 104),Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4424,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1374 27),Z5596,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2483 u104 104),Z7629,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3303⟩,⟨⟨(R u30 Z677 30),Z4594,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u92 Z1651 92),(R (R Z6754 u34 34) u98 98),(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2677,Z3522⟩,⟨⟨Z898,(R (R Z4766 u8 8) u72 72),Z898,Z898⟩,⟨Z2147,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2147,Z2147⟩,Z2876,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z2382,(R (R (R Z7356 u34 34) u77 77) u98 98),Z2382,Z2382⟩,(R Z3207 u94 94)⟩,⟨⟨Z484,Z4468,Z484,Z484⟩,⟨Z1461,Z5670,Z1461,Z1461⟩,⟨Z2571,Z7680,Z2571,Z2571⟩,Z3351⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4646,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨Z1815,(R (R Z6842 u34 34) u98 98),Z1815,Z1815⟩,(R u101 Z2738 101),Z3603⟩,⟨⟨Z930,(R (R Z4803 u8 8) u72 72),Z930,Z930⟩,⟨Z2198,(R (R Z7014 u70 70) u104 104),Z2198,Z2198⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4268,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1200 u83 83) u95 95),(R Z5348 u120 120),(R (R Z1200 u83 83) u95 95),(R (R Z1200 u83 83) u95 95)⟩,⟨(R Z2429 u103 103),(R (R Z7448 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z566,Z4512,Z566,Z566⟩,⟨(R u30 Z1511 30),Z5763,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2626,(R (R Z7749 u34 34) u98 98),Z2626,Z2626⟩,Z3390⟩,⟨⟨(R (R Z775 u75 75) u95 95),(R Z4694 u120 120),(R (R Z775 u75 75) u95 95),(R (R Z775 u75 75) u95 95)⟩,⟨Z1864,(R Z6900 u70 70),Z1864,Z1864⟩,(R Z2804 u102 102),Z3708⟩,⟨⟨(R Z1014 u28 28),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2239,(R Z7110 u104 104),Z2239,Z2239⟩,(R u121 Z2979 121),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4322,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z5452,Z1232,Z1232⟩,⟨Z2453,(R Z7541 u104 104),Z2453,Z2453⟩,Z3279⟩,⟨⟨(R u92 Z608 92),Z4544,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u27 Z1559 27),(R Z5859 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2656,(R Z7774 u104 104),Z2656,Z2656⟩,Z3469⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6938 u70 70) u104 104),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R (R Z2856 u103 103) u120 120),Z3787⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z4863 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2266,(R (R Z7205 u34 34) u98 98),Z2266,Z2266⟩,(R u92 Z3091 92),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4132,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨Z2359,(R Z7270 u104 104),Z2359,Z2359⟩,Z3158⟩,⟨⟨(R u1 Z411 1),Z4432,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u91 Z1423 91) 92),(R Z5604 u120 120),(R u92 (R u91 Z1423 91) 92),(R u92 (R u91 Z1423 91) 92)⟩,⟨(R u121 Z2516 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨(R u30 Z681 30),(R Z4608 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6769 u34 34) u77 77) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2687,Z3546⟩,⟨⟨Z907,(R (R Z4785 u8 8) u72 72),Z907,Z907⟩,⟨Z2162,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2162,Z2162⟩,Z2880,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4202,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z5141,Z1158,Z1158⟩,⟨Z2401,(R (R (R Z7360 u34 34) u77 77) u98 98),Z2401,Z2401⟩,Z3219⟩,⟨⟨Z498,Z4476,Z498,Z498⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),Z5724,(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨Z2585,(R (R Z7735 u34 34) u98 98),Z2585,Z2585⟩,Z3357⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4662,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1824,Z6849,Z1824,Z1824⟩,(R u101 Z2746 101),Z3642⟩,⟨⟨Z934,(R (R Z4811 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z2219 u75 75) u123 123),(R Z7023 u70 70),(R (R Z2219 u75 75) u123 123),(R (R Z2219 u75 75) u123 123)⟩,(R u57 Z2949 57),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4278,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,Z5379,Z1206,Z1206⟩,⟨Z2435,(R Z7467 u104 104),Z2435,Z2435⟩,Z3267⟩,⟨⟨Z580,Z4520,Z580,Z580⟩,⟨(R u30 Z1515 30),Z5774,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R (R Z2644 u83 83) u123 123),(R (R Z7756 u34 34) u98 98),(R (R Z2644 u83 83) u123 123),(R (R Z2644 u83 83) u123 123)⟩,Z3418⟩,⟨⟨Z780,Z4704,Z780,Z780⟩,⟨(R Z1869 u104 104),(R (R Z6909 u70 70) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2813,Z3752⟩,⟨⟨Z1028,(R (R Z4842 u8 8) u72 72),Z1028,Z1028⟩,⟨Z2251,(R (R Z7135 u34 34) u98 98),Z2251,Z2251⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4344,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5492,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2458,(R Z7570 u104 104),Z2458,Z2458⟩,Z3283⟩,⟨⟨Z621,Z4552,Z621,Z621⟩,⟨(R u27 Z1570 27),(R Z5871 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2660,(R Z7799 u104 104),Z2660,Z2660⟩,Z3475⟩,⟨⟨Z822,(R (R Z4754 u8 8) u72 72),Z822,Z822⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z6951 u70 70) u104 104),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,Z2862,Z3821⟩,⟨⟨Z1091,(R (R Z4867 u8 8) u72 72),Z1091,Z1091⟩,⟨Z2271,Z7221,Z2271,Z2271⟩,(R u92 Z3096 92),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1115 30),Z5089,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2368,(R (R (R Z7297 u34 34) u77 77) u98 98),Z2368,Z2368⟩,Z3187⟩,⟨⟨Z471,Z4444,Z471,Z471⟩,⟨(R u92 (R u91 Z1427 91) 92),Z5636,(R u92 (R u91 Z1427 91) 92),(R u92 (R u91 Z1427 91) 92)⟩,⟨Z2537,(R (R Z7651 u34 34) u98 98),Z2537,Z2537⟩,Z3319⟩,⟨⟨(R u30 Z685 30),Z4618,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6798 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R Z2694 u120 120),Z3551⟩,⟨⟨Z913,(R (R (R Z4795 u8 8) u72 72) u120 120),Z913,Z913⟩,⟨(R Z2168 u98 98),(R (R (R Z7000 u34 34) u70 70) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2917 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4226,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,(R Z5174 u120 120),Z1177,Z1177⟩,⟨(R Z2407 u39 39),(R (R Z7375 u77 77) u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3239⟩,⟨⟨Z509,Z4486,Z509,Z509⟩,⟨(R u30 Z1503 30),Z5737,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2592 u98 98),(R (R Z7740 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3375⟩,⟨⟨Z731,Z4670,Z731,Z731⟩,⟨Z1828,(R Z6859 u104 104),Z1828,Z1828⟩,Z2768,Z3649⟩,⟨⟨(R u27 Z954 27),(R (R Z4817 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2223,(R Z7045 u104 104),Z2223,Z2223⟩,(R u57 Z2953 57),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z4296,Z149,Z149⟩,⟨Z1216,(R Z5414 u120 120),Z1216,Z1216⟩,⟨Z2442,(R Z7504 u104 104),Z2442,Z2442⟩,Z3271⟩,⟨⟨(R Z590 u28 28),Z4528,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u30 Z1520 30),(R Z5798 u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2648,(R (R Z7764 u34 34) u98 98),Z2648,Z2648⟩,Z3437⟩,⟨⟨(R Z799 u8 8),(R Z4714 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1901 101),(R (R Z6923 u70 70) u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2829 u39 39) u53 53),Z3757⟩,⟨⟨(R u92 Z1032 92),(R (R Z4852 u8 8) u72 72),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2255,(R Z7173 u77 77),Z2255,Z2255⟩,Z3069,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4372,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5538 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2467,(R (R Z7593 u34 34) u98 98),Z2467,Z2467⟩,Z3289⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4570,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1614,(R (R Z6715 u70 70) u77 77),Z1614,Z1614⟩,⟨Z2664,(R Z7808 u104 104),Z2664,Z2664⟩,Z3493⟩,⟨⟨(R Z828 u72 72),(R (R Z4758 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u121 Z2102 121),(R (R Z6963 u70 70) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2866,Z3825⟩,⟨⟨Z1095,(R (R Z4887 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2275,Z7236,Z2275,Z2275⟩,(R u57 Z3106 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5116,Z1134,Z1134⟩,⟨(R Z2377 u102 102),(R (R Z7324 u77 77) u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3198⟩,⟨⟨Z480,(R Z4456 u120 120),Z480,Z480⟩,⟨(R u92 Z1446 92),Z5656,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2563,(R Z7665 u104 104),Z2563,Z2563⟩,Z3331⟩,⟨⟨Z689,(R Z4634 u120 120),Z689,Z689⟩,⟨Z1799,Z6825,Z1799,Z1799⟩,(R u101 Z2729 101),Z3572⟩,⟨⟨Z924,(R (R Z4799 u8 8) u72 72),Z924,Z924⟩,⟨Z2188,(R (R Z7009 u70 70) u104 104),Z2188,Z2188⟩,(R u121 Z2933 121),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4240 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1195 u83 83) u95 95),(R Z5187 u120 120),(R (R Z1195 u83 83) u95 95),(R (R Z1195 u83 83) u95 95)⟩,⟨Z2415,(R (R Z7424 u34 34) u98 98),Z2415,Z2415⟩,(R Z3258 u123 123)⟩,⟨⟨(R u27 Z522 27),Z4502,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u30 Z1507 30),Z5750,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2613,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2613,Z2613⟩,Z3384⟩,⟨⟨Z759,(R Z4680 u120 120),Z759,Z759⟩,⟨Z1838,(R Z6889 u70 70),Z1838,Z1838⟩,Z2797,Z3691⟩,⟨⟨Z1002,(R (R Z4826 u8 8) u72 72),Z1002,Z1002⟩,⟨Z2231,(R Z7087 u104 104),Z2231,Z2231⟩,(R u121 Z2974 121),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4308,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1225 u8 8),Z5436,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2446,(R (R Z7526 u34 34) u98 98),Z2446,Z2446⟩,Z3275⟩,⟨⟨Z604,Z4536,Z604,Z604⟩,⟨(R u30 Z1525 30),Z5851,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2652,(R Z7769 u104 104),Z2652,Z2652⟩,Z3445⟩,⟨⟨Z804,Z4724,Z804,Z804⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z6927 u70 70) u77 77),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,Z2847,Z3775⟩,⟨⟨(R Z1038 u83 83),(R (R Z4858 u8 8) u72 72),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2261,(R (R Z7192 u34 34) u98 98),Z2261,Z2261⟩,(R Z3076 u28 28),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4406 u120 120),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1331 u28 28),Z5587,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2474,(R Z7597 u104 104),Z2474,Z2474⟩,Z3296⟩,⟨⟨Z673,Z4584,Z673,Z673⟩,⟨Z1626,(R Z6727 u70 70),Z1626,Z1626⟩,⟨Z2670,(R Z7814 u104 104),Z2670,Z2670⟩,Z3512⟩,⟨⟨(R u65 Z862 65),(R (R Z4762 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z2130,(R Z6975 u70 70),Z2130,Z2130⟩,Z2870,Z3854⟩,⟨⟨(R u30 Z1100 30),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u101 Z2313 101),(R (R Z7253 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121),(R Z4106 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R (R Z4901 u8 8) u72 72),Z1105,Z1105⟩,⟨Z2342,(R Z7266 u104 104),Z2342,Z2342⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z352 u103 103),Z4426,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u27 Z1377 27) u28 28),Z5598,(R (R u27 Z1377 27) u28 28),(R (R u27 Z1377 27) u28 28)⟩,⟨(R Z2486 u104 104),(R (R Z7643 u34 34) u98 98),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3306⟩,⟨⟨Z678,Z4596,Z678,Z678⟩,⟨Z1652,(R Z6756 u104 104),Z1652,Z1652⟩,Z2681,Z3524⟩,⟨⟨Z904,(R (R Z4767 u8 8) u72 72),Z904,Z904⟩,⟨Z2150,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2150,Z2150⟩,Z2877,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,Z5128,Z1151,Z1151⟩,⟨Z2388,(R (R (R Z7357 u34 34) u77 77) u98 98),Z2388,Z2388⟩,(R Z3208 u94 94)⟩,⟨⟨Z485,Z4470,Z485,Z485⟩,⟨(R (R (R (R Z1494 u77 77) u89 89) u94 94) u95 95),(R Z5689 u120 120),(R (R (R (R Z1494 u77 77) u89 89) u94 94) u95 95),(R (R (R (R Z1494 u77 77) u89 89) u94 94) u95 95)⟩,⟨Z2574,Z7683,Z2574,Z2574⟩,Z3352⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z4650,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R Z1817 u103 103),(R (R Z6844 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u101 Z2740 101),Z3613⟩,⟨⟨Z931,(R (R Z4806 u8 8) u72 72),Z931,Z931⟩,⟨Z2201,(R (R Z7015 u70 70) u104 104),Z2201,Z2201⟩,Z2946,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4270,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨(R Z2430 u103 103),Z7457,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3264⟩,⟨⟨Z570,Z4514,Z570,Z570⟩,⟨(R u30 Z1512 30),(R Z5764 u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2632,(R (R Z7750 u34 34) u98 98),Z2632,Z2632⟩,Z3413⟩,⟨⟨(R (R (R Z776 u75 75) u77 77) u95 95),(R Z4696 u120 120),(R (R (R Z776 u75 75) u77 77) u95 95),(R (R (R Z776 u75 75) u77 77) u95 95)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z6901 u70 70) u77 77),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R (R Z2805 u102 102) u120 120),Z3716⟩,⟨⟨(R Z1015 u28 28),(R (R Z4836 u8 8) u72 72),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z2242,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2242,Z2242⟩,(R u121 Z2980 121),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4324,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨Z2454,(R Z7543 u104 104),Z2454,Z2454⟩,Z3280⟩,⟨⟨Z609,Z4546,Z609,Z609⟩,⟨(R u27 Z1560 27),(R Z5863 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2657,(R Z7775 u104 104),Z2657,Z2657⟩,Z3470⟩,⟨⟨Z815,(R (R Z4733 u8 8) u72 72),Z815,Z815⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6940 u70 70),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R (R Z2857 u103 103) u120 120),Z3799⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R (R Z4864 u8 8) u72 72) u120 120),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2267,(R Z7207 u104 104),Z2267,Z2267⟩,(R u92 Z3093 92),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4138,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u30 Z1109 30),(R Z5017 u120 120),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2362,(R Z7271 u104 104),Z2362,Z2362⟩,(R u30 Z3173 30)⟩,⟨⟨(R u65 Z441 65),Z4434,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u91 Z1424 91) 92),Z5606,(R u92 (R u91 Z1424 91) 92),(R u92 (R u91 Z1424 91) 92)⟩,⟨(R u121 Z2519 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3314 u120 120)⟩,⟨⟨Z682,Z4610,Z682,Z682⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6773 u77 77),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2688,Z3547⟩,⟨⟨Z908,(R (R Z4788 u8 8) u72 72),Z908,Z908⟩,⟨(R Z2164 u98 98),(R (R (R Z6997 u34 34) u70 70) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,Z2881,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,Z5146,Z1163,Z1163⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7366 u77 77),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3233⟩,⟨⟨Z506,Z4478,Z506,Z506⟩,⟨(R (R (R Z1499 u77 77) u89 89) u95 95),(R Z5734 u120 120),(R (R (R Z1499 u77 77) u89 89) u95 95),(R (R (R Z1499 u77 77) u89 89) u95 95)⟩,⟨(R Z2588 u98 98),(R (R Z7736 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3359⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨Z1825,Z6852,Z1825,Z1825⟩,Z2753,Z3644⟩,⟨⟨Z935,(R (R Z4812 u8 8) u72 72),Z935,Z935⟩,⟨(R (R Z2220 u75 75) u123 123),(R Z7026 u70 70),(R (R Z2220 u75 75) u123 123),(R (R Z2220 u75 75) u123 123)⟩,(R u57 Z2950 57),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4280,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1208,(R Z5404 u120 120),Z1208,Z1208⟩,⟨Z2438,(R (R Z7491 u34 34) u98 98),Z2438,Z2438⟩,Z3268⟩,⟨⟨Z583,Z4522,Z583,Z583⟩,⟨(R u30 Z1517 30),(R Z5775 u120 120),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2645 u83 83) u123 123),(R (R Z7759 u34 34) u98 98),(R (R Z2645 u83 83) u123 123),(R (R Z2645 u83 83) u123 123)⟩,Z3425⟩,⟨⟨Z783,Z4708,Z783,Z783⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6911 u70 70),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,Z2815,Z3754⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2252,Z7141,Z2252,Z2252⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4356 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5505 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2462,(R (R Z7588 u34 34) u98 98),Z2462,Z2462⟩,Z3284⟩,⟨⟨(R Z639 u5 5),Z4554,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1571 27),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2661,(R Z7804 u104 104),Z2661,Z2661⟩,Z3488⟩,⟨⟨(R Z824 u72 72),(R (R Z4755 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u57 Z2067 57),(R Z6956 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2863,Z3822⟩,⟨⟨Z1092,(R (R Z4876 u8 8) u72 72),Z1092,Z1092⟩,⟨Z2272,(R (R Z7228 u34 34) u98 98),Z2272,Z2272⟩,(R u92 Z3098 92),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4150,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z5090,Z1122,Z1122⟩,⟨Z2371,(R (R Z7299 u77 77) u104 104),Z2371,Z2371⟩,Z3192⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨(R u92 (R u91 Z1428 91) 92),Z5637,(R u92 (R u91 Z1428 91) 92),(R u92 (R u91 Z1428 91) 92)⟩,⟨Z2541,(R Z7661 u104 104),Z2541,Z2541⟩,Z3320⟩,⟨⟨Z686,Z4620,Z686,Z686⟩,⟨(R (R Z1787 u33 33) u39 39),Z6802,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R Z2695 u120 120),Z3563⟩,⟨⟨Z920,(R (R Z4796 u8 8) u72 72),Z920,Z920⟩,⟨(R Z2169 u98 98),(R (R Z7001 u70 70) u104 104),(R Z2169 u98 98),(R Z2169 u98 98)⟩,(R u57 Z2923 57),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1178,Z5176,Z1178,Z1178⟩,⟨(R (R Z2408 u39 39) u45 45),(R (R Z7376 u77 77) u104 104),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,Z3240⟩,⟨⟨Z510,Z4488,Z510,Z510⟩,⟨(R u30 Z1504 30),(R Z5747 u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2593 u98 98),(R (R (R Z7741 u34 34) u98 98) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3376⟩,⟨⟨Z733,Z4672,Z733,Z733⟩,⟨Z1835,(R Z6862 u104 104),Z1835,Z1835⟩,Z2784,Z3651⟩,⟨⟨Z989,(R (R Z4819 u8 8) u72 72),Z989,Z989⟩,⟨Z2226,(R (R (R Z7058 u34 34) u77 77) u98 98),Z2226,Z2226⟩,(R u57 Z2955 57),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R Z4298 u120 120),Z161,Z161⟩,⟨Z1219,(R Z5427 u120 120),Z1219,Z1219⟩,⟨Z2443,Z7509,Z2443,Z2443⟩,Z3272⟩,⟨⟨(R Z591 u28 28),Z4530,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u30 Z1521 30),(R Z5819 u120 120),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2649,(R (R Z7765 u34 34) u98 98),Z2649,Z2649⟩,Z3439⟩,⟨⟨(R Z801 u8 8),(R Z4716 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1902 101),(R (R (R Z6924 u70 70) u77 77) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z2830 u39 39) u53 53),Z3760⟩,⟨⟨(R u92 Z1033 92),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2256,(R (R (R Z7178 u34 34) u77 77) u98 98),Z2256,Z2256⟩,Z3073,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4386,Z300,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5568 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2468,(R (R Z7594 u34 34) u98 98),Z2468,Z2468⟩,Z3291⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4574 u120 120),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u30 Z1620 30),(R Z6719 u70 70),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2665,(R Z7810 u104 104),Z2665,Z2665⟩,Z3495⟩,⟨⟨(R Z829 u72 72),(R (R Z4759 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u121 Z2106 121),(R Z6966 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2867,Z3828⟩,⟨⟨Z1096,(R (R Z4888 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u101 Z2304 101),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3118 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5117,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z2379 u102 102),(R (R Z7335 u77 77) u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3201⟩,⟨⟨Z481,Z4458,Z481,Z481⟩,⟨Z1447,(R Z5659 u120 120),Z1447,Z1447⟩,⟨(R Z2564 u34 34),Z7673,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3337⟩,⟨⟨(R u30 Z690 30),(R Z4636 u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1812 u103 103),(R (R Z6839 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u101 Z2732 101),Z3579⟩,⟨⟨Z925,(R (R Z4800 u8 8) u72 72),Z925,Z925⟩,⟨Z2193,(R (R Z7010 u70 70) u104 104),Z2193,Z2193⟩,(R u121 Z2939 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4242,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1196 u83 83) u95 95),(R Z5189 u120 120),(R (R Z1196 u83 83) u95 95),(R (R Z1196 u83 83) u95 95)⟩,⟨Z2418,Z7430,Z2418,Z2418⟩,(R (R Z3259 u95 95) u123 123)⟩,⟨⟨(R u27 Z531 27),Z4504,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1508 30),Z5751,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2616,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2616,Z2616⟩,Z3385⟩,⟨⟨(R (R (R Z771 u75 75) u77 77) u95 95),Z4682,(R (R (R Z771 u75 75) u77 77) u95 95),(R (R (R Z771 u75 75) u77 77) u95 95)⟩,⟨Z1852,(R (R (R Z6891 u34 34) u70 70) u98 98),Z1852,Z1852⟩,(R (R Z2800 u102 102) u120 120),Z3692⟩,⟨⟨Z1005,(R (R Z4827 u8 8) u72 72),Z1005,Z1005⟩,⟨Z2233,(R (R Z7097 u34 34) u98 98),Z2233,Z2233⟩,(R u121 Z2975 121),(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z4310,Z165,Z165⟩,⟨(R Z1227 u8 8),Z5438,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2449,(R (R Z7527 u34 34) u98 98),Z2449,Z2449⟩,Z3276⟩,⟨⟨(R u92 Z605 92),(R Z4538 u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1526 30),(R Z5853 u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2653,(R Z7770 u104 104),Z2653,Z2653⟩,Z3446⟩,⟨⟨Z806,Z4726,Z806,Z806⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z6928 u70 70) u77 77),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,Z2850,Z3776⟩,⟨⟨Z1042,(R (R Z4860 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2262,(R Z7194 u104 104),Z2262,Z2262⟩,(R Z3077 u28 28),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z4408 u120 120),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u92 Z1347 92),Z5588,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2477,(R Z7607 u104 104),Z2477,Z2477⟩,Z3297⟩,⟨⟨(R u30 Z674 30),Z4586,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R Z1631 u28 28),Z6731,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2672,(R Z7815 u104 104),Z2672,Z2672⟩,Z3517⟩,⟨⟨(R u65 Z866 65),(R (R Z4763 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2140,(R Z6978 u70 70),Z2140,Z2140⟩,Z2873,Z3858⟩,⟨⟨Z1101,(R (R Z4895 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u101 Z2316 101),(R (R Z7254 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121),(R Z4108 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1106 30),(R (R Z4902 u8 8) u72 72),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2356,(R Z7267 u104 104),Z2356,Z2356⟩,(R u121 Z3150 121)⟩,⟨⟨Z406,Z4428,Z406,Z406⟩,⟨(R u92 (R u91 Z1421 91) 92),Z5599,(R u92 (R u91 Z1421 91) 92),(R u92 (R u91 Z1421 91) 92)⟩,⟨(R Z2487 u104 104),(R (R (R Z7644 u34 34) u98 98) u104 104),(R Z2487 u104 104),(R Z2487 u104 104)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u30 Z679 30),Z4602,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R Z1656 u94 94) u95 95),Z6759,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,Z2682,Z3525⟩,⟨⟨Z905,(R (R Z4774 u8 8) u72 72),Z905,Z905⟩,⟨Z2155,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2155,Z2155⟩,Z2878,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4184,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,Z5136,Z1152,Z1152⟩,⟨Z2389,(R (R (R Z7358 u34 34) u77 77) u98 98),Z2389,Z2389⟩,(R Z3210 u94 94)⟩,⟨⟨Z492,Z4472,Z492,Z492⟩,⟨(R (R (R Z1495 u89 89) u94 94) u95 95),Z5691,(R (R (R Z1495 u89 89) u94 94) u95 95),(R (R (R Z1495 u89 89) u94 94) u95 95)⟩,⟨Z2578,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2578,Z2578⟩,Z3353⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R Z4658 u120 120),(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨Z1818,(R (R Z6846 u34 34) u98 98),Z1818,Z1818⟩,(R u101 Z2742 101),Z3616⟩,⟨⟨Z932,(R (R (R Z4809 u8 8) u72 72) u120 120),Z932,Z932⟩,⟨Z2207,(R Z7017 u70 70),Z2207,Z2207⟩,(R u57 Z2947 57),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4272,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1202,Z5376,Z1202,Z1202⟩,⟨(R Z2432 u103 103),(R Z7463 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3265⟩,⟨⟨Z576,Z4516,Z576,Z576⟩,⟨(R u30 Z1513 30),Z5765,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2641 u123 123),(R (R Z7754 u34 34) u98 98),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3415⟩,⟨⟨Z777,Z4698,Z777,Z777⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6902 u70 70),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,Z2806,Z3718⟩,⟨⟨(R u92 Z1026 92),(R (R Z4838 u8 8) u72 72),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2243,(R (R Z7132 u34 34) u98 98),Z2243,Z2243⟩,(R u121 Z2981 121),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4328,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1249 u120 120),Z5462,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2455,(R Z7545 u104 104),Z2455,Z2455⟩,Z3281⟩,⟨⟨(R u92 Z610 92),Z4548,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u27 Z1565 27),(R Z5869 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2658,Z7793,Z2658,Z2658⟩,Z3471⟩,⟨⟨Z816,(R (R Z4752 u8 8) u72 72),Z816,Z816⟩,⟨(R u38 Z2025 38),(R Z6947 u70 70),(R u38 Z2025 38),(R u38 Z2025 38)⟩,Z2860,Z3818⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z4865 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2268,Z7211,Z2268,Z2268⟩,(R u92 Z3094 92),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1112 30),Z5082,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2365,Z7279,Z2365,Z2365⟩,(R u30 Z3174 30)⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4438,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u92 (R u91 Z1425 91) 92),Z5615,(R u92 (R u91 Z1425 91) 92),(R u92 (R u91 Z1425 91) 92)⟩,⟨(R u121 Z2525 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u30 Z683 30),Z4612,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1765,(R (R Z6783 u34 34) u98 98),Z1765,Z1765⟩,Z2689,Z3548⟩,⟨⟨Z909,(R (R Z4789 u8 8) u72 72),Z909,Z909⟩,⟨(R Z2165 u98 98),(R (R (R Z6998 u34 34) u70 70) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z2885,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1164,Z5151,Z1164,Z1164⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7371 u77 77) u104 104),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3234⟩,⟨⟨Z507,Z4480,Z507,Z507⟩,⟨(R u30 Z1501 30),Z5735,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2590 u98 98),(R (R Z7737 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3372⟩,⟨⟨Z726,Z4666,Z726,Z726⟩,⟨Z1826,(R Z6856 u104 104),Z1826,Z1826⟩,Z2764,Z3645⟩,⟨⟨(R u27 Z941 27),(R (R Z4815 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2221 u75 75) u123 123),(R Z7027 u70 70),(R (R Z2221 u75 75) u123 123),(R (R Z2221 u75 75) u123 123)⟩,(R u57 Z2951 57),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4282,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,Z5405,Z1210,Z1210⟩,⟨Z2440,(R Z7493 u104 104),Z2440,Z2440⟩,Z3269⟩,⟨⟨(R Z588 u28 28),Z4524,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u30 Z1518 30),Z5776,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2646 u83 83) u123 123),(R (R Z7761 u34 34) u98 98),(R (R Z2646 u83 83) u123 123),(R (R Z2646 u83 83) u123 123)⟩,Z3432⟩,⟨⟨Z796,(R Z4710 u120 120),Z796,Z796⟩,⟨(R u101 Z1898 101),(R (R Z6917 u70 70) u77 77),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2824,Z3755⟩,⟨⟨(R u92 Z1030 92),(R (R Z4847 u8 8) u72 72),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2253,(R Z7147 u104 104),Z2253,Z2253⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4360,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5516,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2464,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2464,Z2464⟩,Z3285⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4562,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1572 27),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2662,(R Z7806 u104 104),Z2662,Z2662⟩,Z3489⟩,⟨⟨Z826,(R (R Z4756 u8 8) u72 72),Z826,Z826⟩,⟨(R u121 Z2093 121),(R Z6959 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2864,Z3823⟩,⟨⟨Z1093,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1093,Z1093⟩,⟨Z2273,(R Z7230 u104 104),Z2273,Z2273⟩,(R Z3099 u123 123),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z5091,Z1125,Z1125⟩,⟨Z2374,(R Z7301 u77 77),Z2374,Z2374⟩,Z3195⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨(R u92 (R u91 Z1429 91) 92),(R Z5643 u120 120),(R u92 (R u91 Z1429 91) 92),(R u92 (R u91 Z1429 91) 92)⟩,⟨Z2554,(R Z7662 u104 104),Z2554,Z2554⟩,Z3321⟩,⟨⟨(R u30 Z687 30),Z4622,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6808 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2696 u120 120),Z3564⟩,⟨⟨Z921,(R (R Z4797 u8 8) u72 72),Z921,Z921⟩,⟨Z2170,(R Z7003 u70 70),Z2170,Z2170⟩,(R u121 Z2931 121),Z3887⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5177,Z1184,Z1184⟩,⟨Z2411,(R Z7387 u77 77),Z2411,Z2411⟩,Z3245⟩,⟨⟨Z511,(R Z4498 u120 120),Z511,Z511⟩,⟨(R u30 Z1505 30),(R Z5748 u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2594,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2594,Z2594⟩,Z3378⟩,⟨⟨Z734,Z4676,Z734,Z734⟩,⟨Z1836,Z6880,Z1836,Z1836⟩,Z2786,Z3689⟩,⟨⟨Z999,(R (R Z4821 u8 8) u72 72),Z999,Z999⟩,⟨Z2227,(R (R Z7072 u34 34) u98 98),Z2227,Z2227⟩,(R u57 Z2956 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4300 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1222 u8 8),Z5431,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2444,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2444,Z2444⟩,Z3273⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R u30 Z1523 30),(R Z5848 u120 120),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2650,(R (R Z7766 u34 34) u98 98),Z2650,Z2650⟩,Z3441⟩,⟨⟨(R Z802 u8 8),(R Z4718 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1903 101),(R (R Z6925 u70 70) u77 77),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2831 u39 39),Z3762⟩,⟨⟨Z1034,(R (R Z4856 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2257,(R (R Z7180 u77 77) u104 104),Z2257,Z2257⟩,(R Z3074 u28 28),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4388,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1307,(R Z5581 u120 120),Z1307,Z1307⟩,⟨Z2471,(R (R Z7595 u34 34) u98 98),Z2471,Z2471⟩,Z3293⟩,⟨⟨Z671,(R Z4576 u120 120),Z671,Z671⟩,⟨(R u30 Z1621 30),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2666,(R Z7812 u104 104),Z2666,Z2666⟩,Z3508⟩,⟨⟨Z830,(R (R Z4760 u8 8) u72 72),Z830,Z830⟩,⟨Z2112,(R Z6970 u70 70),Z2112,Z2112⟩,Z2868,Z3829⟩,⟨⟨(R u30 Z1097 30),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u101 Z2307 101),(R (R Z7250 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4174 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u94 94),Z5125,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2380 u102 102),(R (R (R Z7353 u34 34) u77 77) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3205⟩,⟨⟨Z482,Z4460,Z482,Z482⟩,⟨(R u30 Z1449 30),Z5661,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2567 u34 34),Z7674,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3339⟩,⟨⟨(R u30 Z691 30),Z4638,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1813 u103 103),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u101 Z2734 101),Z3598⟩,⟨⟨Z927,(R (R Z4801 u8 8) u72 72),Z927,Z927⟩,⟨Z2194,(R (R Z7011 u70 70) u104 104),Z2194,Z2194⟩,(R u121 Z2940 121),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u83 83),Z5190,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2421,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2421,Z2421⟩,(R (R Z3260 u95 95) u123 123)⟩,⟨⟨Z534,Z4508,Z534,Z534⟩,⟨(R u30 Z1509 30),Z5752,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2621,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2621,Z2621⟩,Z3386⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4684,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1853,(R (R Z6893 u70 70) u104 104),Z1853,Z1853⟩,(R (R Z2802 u102 102) u120 120),Z3694⟩,⟨⟨Z1008,(R (R Z4828 u8 8) u72 72),Z1008,Z1008⟩,⟨Z2235,(R Z7099 u104 104),Z2235,Z2235⟩,(R u121 Z2977 121),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4312,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1228,Z5441,Z1228,Z1228⟩,⟨Z2451,(R (R Z7528 u34 34) u98 98),Z2451,Z2451⟩,Z3277⟩,⟨⟨Z606,(R Z4540 u120 120),Z606,Z606⟩,⟨(R u27 Z1554 27),Z5854,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2654,(R Z7772 u104 104),Z2654,Z2654⟩,Z3447⟩,⟨⟨Z807,Z4728,Z807,Z807⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z6931 u70 70) u77 77),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R (R Z2853 u103 103) u120 120),Z3783⟩,⟨⟨Z1044,(R (R Z4861 u8 8) u72 72),Z1044,Z1044⟩,⟨Z2263,Z7196,Z2263,Z2263⟩,Z3089,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4412,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5591,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2480,(R Z7608 u104 104),Z2480,Z2480⟩,Z3300⟩,⟨⟨Z675,Z4588,Z675,Z675⟩,⟨(R u92 Z1649 92),(R Z6748 u77 77),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2675,(R Z7817 u104 104),Z2675,Z2675⟩,Z3519⟩,⟨⟨(R u65 Z875 65),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z2141 u34 34),(R Z6979 u70 70),(R Z2141 u34 34),(R Z2141 u34 34)⟩,Z2874,Z3859⟩,⟨⟨Z1102,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1102,Z1102⟩,⟨(R Z2325 u77 77),(R (R Z7255 u34 34) u98 98),(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u121 Z3142 121),Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24017 ok24017)
