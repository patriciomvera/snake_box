import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s25271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928699289640) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 1062947927477813256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832771277) (lf 1044916484390076436) (lf 14832771277) (lf 14832771277)) (lf 2007157)) (node (node (lf 94568470126724) (lf 116558433779736) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 114361222430762) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376104027) (lf 8707800041680603316260) (lf 6376104027) (lf 6376104027)) (lf 9445872513899808129212)) (node (node (lf 88520954912905) (lf 116561118134336) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 8117197971152999383048) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 8191345269503022563398) (lf 6510321697) (lf 6510321697)) (lf 3326223)) (node (node (lf 14966595743) (lf 8412499016312405999656) (lf 14966595743) (lf 14966595743)) (node (lf 17114341567) (lf 103363488743436) (lf 17114341567) (lf 17114341567)) (lf 16712016101) (lf 3211615))) (node (node (node (lf 1335443) (lf 1008913530995081268) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1062947927746248716) (lf 1384489) (lf 1384489)) (node (lf 15101206733) (lf 8191291198819703324692) (lf 15101206733) (lf 15101206733)) (lf 16443416757)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 864788446912544936) (lf 891816092325429308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861148) (lf 1153049056546455594) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841345)) (node (node (lf 14698143891) (lf 139653010145376) (lf 14698143891) (lf 14698143891)) (node (lf 16845889723) (lf 1152996279987814408) (lf 16845889723) (lf 16845889723)) (node (lf 141302345474209) (lf 9445732885811436437596) (lf 141302345474209) (lf 141302345474209)) (lf 3457321)) (node (node (lf 35736342732825) (lf 1135012670757371968) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241712) (lf 8117504218126684389388) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 200119438647396) (lf 3473779))) (node (node (node (lf 11074183301) (lf 1144021520621748288) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 1062947927880466446) (lf 128105521160357) (lf 128105521160357)) (node (lf 134154714497172) (lf 114359947362336) (lf 134154714497172) (lf 134154714497172)) (lf 2056315)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 15570108467) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690001951) (lf 129754989428796) (lf 53332690001951) (lf 53332690001951)) (lf 141304358772929)) (node (node (lf 51131384569877) (lf 954857689203769368) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187765) (lf 8117459179931387346952) (lf 106115557187765) (lf 106115557187765)) (lf 128108474425509) (lf 3506485)) (node (node (lf 123705863938201) (lf 8412670162993851039802) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630403) (lf 9529802766) (lf 1630403) (lf 1630403)) (lf 139653682086062) (lf 3539327))) (node (node (node (lf 2751668233) (lf 1144037463741677664) (lf 2751668233) (lf 2751668233)) (node (lf 97318390243469) (lf 1044933530578911264) (lf 97318390243469) (lf 97318390243469)) (node (lf 794711) (lf 8191345248612301635616) (lf 794711) (lf 794711)) (lf 70926889492541)) (node (node (lf 10671562903) (lf 136351119769646) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 999913478498795600) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 127557308317776) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178761)) (node (node (lf 121506840682645) (lf 7822203199355556839452) (lf 121506840682645) (lf 121506840682645)) (node (lf 7084401006900703232156) (lf 7674512144379207122956) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108608413863) (lf 3162443)) (node (node (lf 55528894308389) (lf 806222407751811080) (lf 55528894308389) (lf 55528894308389)) (node (lf 663561) (lf 8707754993589701623822) (lf 663561) (lf 663561)) (lf 1153051262549885104) (lf 15436636262)))) (node (node (node (node (lf 155655) (lf 1144021519011135528) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 806232303625043980) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 7305757411287486660628) (lf 14832738445) (lf 14832738445)) (lf 8389566549)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 129754385449002) (lf 11745419407) (lf 11745419407)) (node (lf 14967070931) (lf 13959299114) (lf 14967070931) (lf 14967070931)) (lf 14093889002893577470046)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 81372987424776) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 8707863110767084290118) (lf 8657838161) (lf 8657838161)) (lf 3490077)) (node (node (lf 122608365609119) (lf 9150611973642008690728) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 114358605185036) (lf 12819226783) (lf 12819226783)) (lf 1117020816129425576) (lf 3457381))) (node (node (node (lf 1089541) (lf 1135014320561684532) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 806234502782550030) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 9445723839029763080212) (lf 14295916691) (lf 14295916691)) (lf 2040055)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 13288128563) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 120958090969136) (lf 123709890928797) (lf 123709890928797)) (lf 70926889590881)) (node (node (lf 119859250970780) (lf 138553901154406) (lf 119859250970780) (lf 119859250970780)) (node (lf 35738222026781) (lf 103363220307976) (lf 35738222026781) (lf 35738222026781)) (lf 1153045214564941984) (lf 3244331)) (node (node (lf 10625756950164884652056) (lf 1117009267364134996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691323553) (lf 9445669791436188024844) (lf 106115691323553) (lf 106115691323553)) (lf 16980484301) (lf 3449251))) (node (node (node (lf 4764852231) (lf 1117009268907638868) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 12013699092) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376054855) (lf 129753110380576) (lf 6376054855) (lf 6376054855)) (lf 8255266875)) (node (node (lf 99516071190661) (lf 12483657786) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 16577822828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105784551419033653416149022) (lf 8191246184813662093372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249050849)) (node (node (lf 10805813397) (lf 7896161310237346398232) (lf 10805813397) (lf 10805813397)) (node (lf 139100906021045) (lf 8117504215927661133832) (lf 139100906021045) (lf 139100906021045)) (lf 134706081079461) (lf 3359035)) (node (node (lf 1008894837821505688) (lf 9298167925027583557696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6912925767) (lf 7674692289463813898254) (lf 6912925767) (lf 6912925767)) (lf 1941681) (lf 13087522846))) (node (node (node (lf 92368171745412) (lf 1144039662764933220) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884133) (lf 806241101328810020) (lf 130304812884133) (lf 130304812884133)) (node (lf 712729) (lf 96768029491236) (lf 712729) (lf 712729)) (lf 114852675792889672658288700)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 1153035865829670992) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 127558113624156) (lf 6510338141) (lf 6510338141)) (lf 3293449)) (node (node (lf 103914386137229) (lf 9150593952646429409308) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 87970325725196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1908841) (lf 3178833)) (node (node (lf 95119098552483) (lf 98415417835528) (lf 95119098552483) (lf 95119098552483)) (node (lf 876623) (lf 8707800029585975410702) (lf 876623) (lf 876623)) (lf 2007267) (lf 94568201084952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456924831846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 806241099718197260) (lf 11342766215) (lf 11342766215)) (node (lf 6376005711) (lf 120956211920916) (lf 6376005711) (lf 6376005711)) (lf 16712114405)) (node (node (lf 9961593097067773902854) (lf 95667980976156) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 16577331248) (lf 35737416622121) (lf 35737416622121)) (node (lf 2056411) (lf 15838576682) (lf 2056411) (lf 2056411)) (lf 17249067231)) (node (node (lf 828750302635278472) (lf 136353669906516) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 6936696422425988169736) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 8560280156475442823248) (lf 123710025212113) (lf 123710025212113)) (lf 3211553)) (node (node (lf 14966579343) (lf 837768498280611892) (lf 14966579343) (lf 14966579343)) (node (lf 35738356162593) (lf 129751768203276) (lf 35738356162593) (lf 35738356162593)) (lf 1941739) (lf 3195245))) (node (node (node (lf 1409392645) (lf 1144021520219095098) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 16577052686) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 96767761055776) (lf 1744981) (lf 1744981)) (lf 8658034793)) (node (node (lf 29139004465171) (lf 95668786282536) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 13959299123) (lf 31339638464533) (lf 31339638464533)) (node (lf 9298167940976811344076) (lf 140749300564016) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14167680482238421270592)) (node (node (lf 18143888187405) (lf 774704908015468568) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 108860778528776) (lf 68723570860061) (lf 68723570860061)) (lf 6913040483) (lf 3178801)) (node (node (lf 10625756967207516209176) (lf 1135030262943416416) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 9445732841830971326476) (lf 141300197728417) (lf 141300197728417)) (lf 1925351) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1026938375871692886) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1062947928283119636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1108007568553951430) (lf 8191246169420499304480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980598971)) (node (node (lf 7822122132367603810436) (lf 15302230116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 990900781685899334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162911) (lf 114362497499206) (lf 123710025162911) (lf 123710025162911)) (lf 17249018049)) (node (node (lf 10537312397) (lf 8265105198911463276568) (lf 10537312397) (lf 10537312397)) (node (lf 106115557138589) (lf 8560280116893024223240) (lf 106115557138589) (lf 106115557138589)) (lf 1099005867797004452) (lf 3277117)) (node (node (lf 1008911880453062808) (lf 9150548947436481200212) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035945575395639430) (lf 122055320911886) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2105553) (lf 13087703092))) (node (node (node (lf 106507) (lf 1144050657881211000) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 936847139790258212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 991317) (lf 114360215797796) (lf 991317) (lf 991317)) (lf 141304224653501)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1062971569863491678) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338129) (lf 129757271130206) (lf 6510338129) (lf 6510338129)) (lf 3260685)) (node (node (lf 8117414157133615890572) (lf 8264898036627138740254) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523358271) (lf 90169349013516) (lf 8523358271) (lf 8523358271)) (lf 66527500754985) (lf 3227993)) (node (node (lf 95119098552453) (lf 16577003528) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328519692063621130) (lf 7305631310497920057364) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023635) (lf 1134990677303123992)))) (node (node (node (node (lf 1597573) (lf 1135014320159031342) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 936847138179645452) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 140747421515796) (lf 6375989263) (lf 6375989263)) (lf 16980549845)) (node (node (lf 10604372102) (lf 117658213859356) (lf 10604372102) (lf 10604372102)) (node (lf 106114751783081) (lf 1044933531652653104) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 1153030364848504874) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099733975230)) (node (node (lf 14698143901) (lf 139652339056726) (lf 14698143901) (lf 14698143901)) (node (lf 11585104751533025091634) (lf 9445453616455050592264) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025113761) (lf 8707863116264642429008) (lf 123710025113761) (lf 123710025113761)) (lf 3227941)) (node (node (lf 8191210140627843072142) (lf 864793394579767354) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35737953509409) (lf 8191246158425383026700) (lf 35737953509409) (lf 35737953509409)) (lf 1941613) (lf 3342701))) (node (node (node (lf 10000343173) (lf 1026927930309902400) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222821) (lf 1112503466699915278) (lf 101716705222821) (lf 101716705222821)) (node (lf 134705007206549) (lf 8117414157129253093408) (lf 134705007206549) (lf 134705007206549)) (lf 9445854497302812360888)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 14765416540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9298154428528259072156) (lf 114361826410556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17249067257)) (node (node (lf 51129505521677) (lf 7895909108658213191704) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 127552476479496) (lf 68723570810909) (lf 68723570810909)) (lf 1876069) (lf 3375413)) (node (node (lf 106113677910169) (lf 8265105214304626065460) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 87970459942926) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892527) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1026943873429831776) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 12013797408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510272597) (lf 8117504229121800667168) (lf 6510272597) (lf 6510272597)) (lf 16846250171)) (node (node (lf 7822230220957885309060) (lf 98967723868206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 1062958375723958342) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 129755660517446) (lf 140202699612319) (lf 140202699612319)) (lf 3162371)) (node (node (lf 14832345229) (lf 810742501396086812) (lf 14832345229) (lf 14832345229)) (node (lf 103915996946589) (lf 5903624713299868942348) (lf 103915996946589) (lf 103915996946589)) (lf 13208400238713586106406) (lf 3408193)) (node (node (lf 15235063971) (lf 9298185950421209350228) (lf 15235063971) (lf 15235063971)) (node (lf 860231) (lf 7674737325460087685134) (lf 860231) (lf 860231)) (lf 17248919761) (lf 14362894422))) (node (node (node (lf 1206980094170578948) (lf 11543969816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 1153019921904435236) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120967193) (lf 129753378816036) (lf 8120967193) (lf 8120967193)) (lf 139104127525053)) (node (node (lf 2214797321) (lf 123157785346106) (lf 2214797321) (lf 2214797321)) (node (lf 8120639541) (lf 6936606350433440595976) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 140753327095916) (lf 53332689952801) (lf 53332689952801)) (lf 3211535)) (node (node (lf 10551960982613777367054) (lf 9150539910550412492830) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 9395585036) (lf 8523341855) (lf 8523341855)) (lf 7047258153) (lf 3277149)) (node (node (lf 99517413499013) (lf 990890333439754248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794243) (lf 9445453623052120358932) (lf 1794243) (lf 1794243)) (lf 2056371) (lf 878307491728326696))))) (node (node (node (node (node (lf 155653) (lf 1035935127954047016) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1153019920025387016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513101) (lf 1153002877057581076) (lf 15906513101) (lf 15906513101)) (lf 8389599349)) (node (node (lf 112160656171140) (lf 117657945423896) (lf 112160656171140) (lf 112160656171140)) (node (lf 11879702695) (lf 120958292295722) (lf 11879702695) (lf 11879702695)) (node (lf 14967087323) (lf 11811553322) (lf 14967087323) (lf 14967087323)) (lf 9335178535360133824700)) (node (node (lf 101715631349909) (lf 123158187999296) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 8190984947447971807240) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8707854103567829532742) (lf 70925010313297) (lf 70925010313297)) (lf 3195157)) (node (node (lf 88521357582479) (lf 9150368779262130241576) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 7305757406889440149516) (lf 12819325103) (lf 12819325103)) (lf 15638241449) (lf 3318163))) (node (node (node (lf 1597587) (lf 1026927929504596020) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1153019920293822476) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034097868) (lf 8707800032884510294036) (lf 15034097868) (lf 15034097868)) (lf 9298276040562678857908)) (node (node (lf 1543675923) (lf 11544018974) (lf 1543675923) (lf 1543675923)) (node (lf 434227) (lf 1112497972228702268) (lf 434227) (lf 434227)) (node (lf 12839492372788973043740) (lf 103365904662576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808609)) (node (node (lf 14698373279) (lf 126459138850916) (lf 14698373279) (lf 14698373279)) (node (lf 1126004373065261234) (lf 96766150443016) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 141302345375905) (lf 3522857)) (node (node (lf 53328528777241) (lf 1144019870012129344) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241696) (lf 8191291194421656813580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980484325) (lf 3252619))) (node (node (node (lf 1105927) (lf 963886881576763476) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 1153019920428040206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269653364884) (lf 120957017227296) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523849851)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 15570722920) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701855) (lf 140750105870396) (lf 69825498701855) (lf 69825498701855)) (lf 17249050873)) (node (node (lf 51131384569869) (lf 1008900884732313624) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 8191246156226359771144) (lf 106115557187757) (lf 106115557187757)) (lf 130307497681061) (lf 3522869)) (node (node (lf 123708011454621) (lf 8486457139288823463994) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728707) (lf 96766553096206) (lf 1728707) (lf 1728707)) (lf 1941737) (lf 3211649))) (node (node (node (lf 9740061028098481635332) (lf 1035953271707844708) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 1062947929088426016) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120967255) (lf 9445723845626832846880) (lf 8120967255) (lf 8120967255)) (lf 70926889361469)) (node (node (lf 10268893319) (lf 138550143057966) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 1112511167710609488) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 129756331606096) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211529)) (node (node (lf 103914654638221) (lf 7896071240443822080028) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697964) (lf 8117234002149041668108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504007367) (lf 3195211)) (node (node (lf 10773132748219717271556) (lf 806225706286743560) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047094281) (lf 9445624756539425865742) (lf 7047094281) (lf 7047094281)) (lf 111830139851395718072385586) (lf 16644595832)))) (node (node (node (node (lf 286727) (lf 107214464712756) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 806234502648332300) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 8117414150532183326740) (lf 15906480269) (lf 15906480269)) (lf 8389566517)) (node (node (lf 1171471) (lf 139648178307096) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 140749501890602) (lf 12819226767) (lf 12819226767)) (node (lf 16846151899) (lf 14764703786) (lf 16846151899) (lf 16846151899)) (lf 14093889002893577470014)) (node (node (lf 720660063086346376) (lf 139650862661696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711688377) (lf 7674512142180183867400) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 9445732873716808532038) (lf 6510223393) (lf 6510223393)) (lf 3522845)) (node (node (lf 10671546511) (lf 9298185926231953539112) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 120955675049996) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 3539301))) (node (node (node (lf 872488965) (lf 1144021519816441908) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 98415820488718) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698602707) (lf 90170691190816) (lf 14698602707) (lf 14698602707)) (lf 2089207)) (node (node (lf 1237139) (lf 136350046027806) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 13289021510) (lf 1466531) (lf 1466531)) (node (lf 123709890863261) (lf 122057602613296) (lf 123709890863261) (lf 123709890863261)) (lf 70926889590849)) (node (node (lf 119859250954386) (lf 138555109113976) (lf 119859250954386) (lf 119859250954386)) (node (lf 68723839311931) (lf 7305757404690416893960) (lf 68723839311931) (lf 68723839311931)) (lf 9445746397716005126304) (lf 3260715)) (node (node (lf 87046201075363972919820312) (lf 1135023665873649748) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557171361) (lf 8191345237617185357836) (lf 106115557171361) (lf 106115557171361)) (lf 16980484269) (lf 3187075))) (node (node (node (lf 9597689991) (lf 1135023667417153620) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 16577101844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609976631495) (lf 140748226822176) (lf 122609976631495) (lf 122609976631495)) (lf 17114833147)) (node (node (lf 117110136316053) (lf 12886310976) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 17181335680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195735) (lf 8707755018878469062716) (lf 123710025195735) (lf 123710025195735)) (lf 17249050817)) (node (node (lf 10805813389) (lf 8265096191712208519192) (lf 10805813389) (lf 10805813389)) (node (lf 103916399599773) (lf 8191291192222633558024) (lf 103916399599773) (lf 103916399599773)) (lf 1099008067021611234) (lf 3391803)) (node (node (lf 8265006124671624773784) (lf 9298185939426093072448) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 126458200121538) (lf 108861181181966) (lf 126458200121538) (lf 126458200121538)) (lf 2105577) (lf 13087604776))) (node (node (node (lf 756688309476966532) (lf 1117019164512288870) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 846775147242684452) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885273) (lf 8117360116132747804708) (lf 8120885273) (lf 8120885273)) (lf 139105067180221)) (node (node (lf 10671546503) (lf 116560312827956) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 999920075568562268) (lf 1368215) (lf 1368215)) (node (lf 53332690051153) (lf 129757136912476) (lf 53332690051153) (lf 53332690051153)) (lf 3178765)) (node (node (lf 121506572181645) (lf 9371954881531346681884) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 7305631306099873546252) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 3211601)) (node (node (lf 99517145063587) (lf 806241099449761800) (lf 99517145063587) (lf 99517145063587)) (node (lf 647179) (lf 9445669792535699652622) (lf 647179) (lf 647179)) (lf 2007251) (lf 1008913529116033048)))) (node (node (node (node (lf 1106053) (lf 136352529481848) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 12013633548) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 122055723565076) (lf 5436465167) (lf 5436465167)) (lf 16712114389)) (node (node (lf 9961593105863866925062) (lf 98966515908636) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 167129056133160) (lf 891811144321777712) (lf 167129056133160) (lf 167129056133160)) (node (lf 1810525) (lf 17180917802) (lf 1810525) (lf 1810525)) (lf 141304358756543)) (node (node (lf 828750302635262088) (lf 138552693194836) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405299277976) (lf 87970057289736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490653) (lf 8707854109065387671632) (lf 141302345490653) (lf 141302345490653)) (lf 3244321)) (node (node (lf 14966841503) (lf 864790096044884020) (lf 14966841503) (lf 14966841503)) (node (lf 35738221944865) (lf 140746884644876) (lf 35738221944865) (lf 35738221944865)) (lf 15906726115) (lf 3244397))) (node (node (node (lf 2483134469) (lf 954870336271843392) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 891811142040076302) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995624981) (lf 7674638256163890004000) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445950943288)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 13960110160) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265136760400524181660) (lf 8560280138883256778800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14167680481138641207360)) (node (node (lf 33537319477269) (lf 6420169582758764707864) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 114358336749576) (lf 35738221977629) (lf 35738221977629)) (lf 15504023779) (lf 3211569)) (node (node (lf 88521357631641) (lf 1135043457082949752) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 81373390077966) (lf 141300197630113) (lf 141300197630113)) (lf 2089195) (lf 3416479))) (node (node (node (lf 10134610055) (lf 1035945575126450262) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 1153019920830693396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108007568553951382) (lf 8560181050895361425440) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747)) (node (node (lf 7822230220957885309074) (lf 16644407416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 999907980940656710) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 120959567364166) (lf 140202833862815) (lf 140202833862815)) (lf 141303956119745)) (node (node (lf 12684861589) (lf 9150548914451132366872) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472885) (lf 78074720927756) (lf 139101174472885) (lf 139101174472885)) (lf 1099008066820260004) (lf 3309885)) (node (node (lf 1335331) (lf 8412724220483030745172) (lf 1335331) (lf 1335331)) (node (lf 663623) (lf 127552879132686) (lf 663623) (lf 663623)) (lf 2105521) (lf 13087752250))) (node (node (node (lf 122891) (lf 1144052856904466556) (lf 122891) (lf 122891)) (node (lf 1062952877965025420) (lf 990890335318802468) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120868889) (lf 120957285662756) (lf 8120868889) (lf 8120868889)) (lf 141304224522429)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1062977067421630568) (lf 1515577) (lf 1515577)) (node (lf 8657838175) (lf 140752387571806) (lf 8657838175) (lf 8657838175)) (lf 3293453)) (node (node (lf 1302559) (lf 864785697058848798) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 7305649320498383061004) (lf 4228341807) (lf 4228341807)) (lf 7047274537) (lf 3178845)) (node (node (lf 125905692598437) (lf 891811141637423112) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679555) (lf 7674566191972782178324) (lf 1679555) (lf 1679555)) (lf 2023603) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 878304193998700596) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 990890333708189708) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 11678113926) (lf 123155772080156) (lf 11678113926) (lf 11678113926)) (node (lf 11879686313) (lf 1062947930162167856) (lf 11879686313) (lf 11879686313)) (node (lf 68725718556701) (lf 990906273405468714) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 12550643859) (lf 125359358771296) (lf 12550643859) (lf 12550643859)) (node (lf 12819341499) (lf 90169080578056) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490593) (lf 9445732879214366670928) (lf 141302345490593) (lf 141302345490593)) (lf 3260709)) (node (node (lf 1318945) (lf 954865387127341114) (lf 1318945) (lf 1318945)) (node (lf 70922862534705) (lf 8560181039900245147660) (lf 70922862534705) (lf 70922862534705)) (lf 200118431989860) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1035935129564659776) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 990890333842407438) (lf 97318121808009) (lf 97318121808009)) (node (lf 134155184283858) (lf 8191201133424225517600) (lf 134155184283858) (lf 134155184283858)) (lf 1153058410315284664)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 16577691740) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976408625308) (lf 120958896275516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358969537)) (node (node (lf 51131384602653) (lf 8412471985918548705304) (lf 51131384602653) (lf 51131384602653)) (node (lf 11658900736126696767540) (lf 129751499767816) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 59930430971941) (lf 3391797)) (node (node (lf 123705863954585) (lf 9298167918430513791028) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 7305631307199385174030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2089135) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1035951072684589152) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 16577200160) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 712789) (lf 8191291205416773091360) (lf 712789) (lf 712789)) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 102266258800686) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1153030368271532102) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 140750776959046) (lf 140202699579551) (lf 140202699579551)) (lf 3293443)) (node (node (lf 14832607389) (lf 864785696924631068) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 6936642381429482881036) (lf 139100905971885) (lf 139100905971885)) (lf 15638257891) (lf 3440961)) (node (node (lf 15235080355) (lf 9150593984532266614870) (lf 15235080355) (lf 15235080355)) (node (lf 581641) (lf 8117459183229922230286) (lf 581641) (lf 581641)) (lf 17248886993) (lf 15033172035))) (node (node (node (lf 147335430619140) (lf 95667712540696) (lf 147335430619140) (lf 147335430619140)) (node (lf 34637904994347) (lf 98418102239274) (lf 34637904994347) (lf 34637904994347)) (node (lf 991257) (lf 140748495257636) (lf 991257) (lf 991257)) (lf 9445872513900345131228)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 76974940848136) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 8117504250012521594950) (lf 70925010329633) (lf 70925010329633)) (lf 3244303)) (node (node (lf 10805829783) (lf 8412724190796216795166) (lf 10805829783) (lf 10805829783)) (node (lf 12953575611) (lf 891789696731267084) (lf 12953575611) (lf 12953575611)) (lf 8121032745) (lf 3293533)) (node (node (lf 6641602578041397330052) (lf 999897532694511624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925315) (lf 90169885884436) (lf 1925315) (lf 1925315)) (lf 1859763) (lf 954870334661230632))))) (node (node (node (node (node (lf 286725) (lf 1116999921246863400) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 806222408020246540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027432077) (lf 96766955749396) (lf 14027432077) (lf 14027432077)) (lf 8121131109)) (node (node (lf 112161729912964) (lf 123155503644696) (lf 112161729912964) (lf 112161729912964)) (node (lf 12819243183) (lf 122057803939882) (lf 12819243183) (lf 12819243183)) (node (lf 14832853203) (lf 891816085010481194) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 101715094446217) (lf 125357211287616) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 78074452492296) (lf 16711622837) (lf 16711622837)) (node (lf 53332555735073) (lf 9445723866517553774662) (lf 53332555735073) (lf 53332555735073)) (lf 3227925)) (node (node (lf 105014166282383) (lf 7822257249148155150376) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 8117414146134136815628) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3342687))) (node (node (node (lf 1597603) (lf 1035935128759353396) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 806225706689396750) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 9445669795834234535956) (lf 14430150867) (lf 14430150867)) (lf 991351)) (node (node (lf 10134659219) (lf 95668115193886) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 999902483382517820) (lf 483379) (lf 483379)) (node (lf 12839492374438441811996) (lf 108863462883376) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023808577)) (node (node (lf 102265185861778) (lf 136354743648356) (lf 102265185861778) (lf 102265185861778)) (node (lf 1548349) (lf 7674638242969750470664) (lf 1548349) (lf 1548349)) (lf 1153045214564942032) (lf 3162411)) (node (node (lf 53330676293661) (lf 963886880033259604) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 8560226075896518934540) (lf 106115691421857) (lf 106115691421857)) (lf 15906676941) (lf 3408249))) (node (node (node (lf 1006706695) (lf 1008922877850550356) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 806234503185203220) (lf 101716705222793) (lf 101716705222793)) (node (lf 134155184283796) (lf 122056528871456) (lf 134155184283796) (lf 134155184283796)) (lf 8389615675)) (node (node (lf 99516339658901) (lf 11678351406) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 15570231400) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825364418591) (lf 7674737350748855124028) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751841)) (node (node (lf 10478020867438799912972) (lf 1116987275789402136) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139101174472891) (lf 8707754990291166740488) (lf 139101174472891) (lf 139101174472891)) (lf 130307766132901) (lf 3408183)) (node (node (lf 123708011454617) (lf 9150539925943575281722) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 103363622961166) (lf 1859779) (lf 1859779)) (lf 2105581) (lf 13087473688))) (node (node (node (lf 756688309476966532) (lf 1117018065000661092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577741) (lf 1153019921635999776) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510272537) (lf 9445732852826087604256) (lf 6510272537) (lf 6510272537)) (lf 68726792364093)) (node (node (lf 14429659287) (lf 139649654702126) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 1044949474772582480) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 140751448047696) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227913)) (node (node (lf 121506840682637) (lf 9298023790048298139676) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401697948) (lf 9445399575458545303564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15503777959) (lf 3293515)) (node (node (lf 10773348921001831055364) (lf 806232303356608520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860169) (lf 8117504219226196017166) (lf 860169) (lf 860169)) (lf 2023669) (lf 16913031292)))) (node (node (node (node (lf 286739) (lf 107215270019136) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 98415686270988) (lf 11342766243) (lf 11342766243)) (node (lf 1062970472298815628) (lf 108861583835156) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 7852564533)) (node (node (lf 43433863667727) (lf 92369446043676) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780697969049742) (lf 846775148047990832) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1827035) (lf 14898937898) (lf 1827035) (lf 1827035)) (lf 115457138711704186634616894)) (node (node (lf 828750302635278484) (lf 117661971955796) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416524441) (lf 8559955857719852957704) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 9445795924111591833670) (lf 8657838113) (lf 8657838113)) (lf 3490079)) (node (node (lf 14966579351) (lf 9150620980841263448104) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 122055186694156) (lf 17114325151) (lf 17114325151)) (lf 7315742763) (lf 3424615))) (node (node (node (lf 1409359877) (lf 954870335869190202) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826477860678582308) (lf 806241099852414990) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430134419) (lf 10737762336) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 1728659) (lf 139648580960286) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 13288529990) (lf 1466515) (lf 1466515)) (node (lf 139103322218653) (lf 127555160834096) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 119859250970770) (lf 139654620758136) (lf 119859250970770) (lf 119859250970770)) (node (lf 33539064504349) (lf 7674692286165279014920) (lf 33539064504349) (lf 33539064504349)) (lf 1153045214564843680) (lf 3309867)) (node (node (lf 10625756967207516225564) (lf 1144030865128407124) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728441) (lf 9445723834631716569100) (lf 141300197728441) (lf 141300197728441)) (lf 15906480301) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1144030866671910996) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 891811142442729492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211661586583) (lf 7674737335355692335136) (lf 118211661586583) (lf 118211661586583)) (lf 16980599019)) (node (node (lf 117110136348821) (lf 14228488276) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 17181892736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195679) (lf 9445624781828193304636) (lf 123710025195679) (lf 123710025195679)) (lf 141304224555201)) (node (node (lf 12684894365) (lf 8412670144302153367576) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021037) (lf 8707800026287440527368) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041039229092) (lf 3522875)) (node (node (lf 1008911880453079196) (lf 8265105231896812109908) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117661100425350) (lf 114358739402766) (lf 117661100425350) (lf 117661100425350)) (lf 1908945) (lf 1597612))) (node (node (node (lf 92369178402950) (lf 1135033563021803622) (lf 92369178402950) (lf 92369178402950)) (node (lf 130304812884109) (lf 12013830180) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967253) (lf 103365099356196) (lf 8120967253) (lf 8120967253)) (lf 139105067049149)) (node (node (lf 14429708439) (lf 123157382692916) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 1044956071842349148) (lf 2023591) (lf 2023591)) (node (lf 70925010329693) (lf 140752253354076) (lf 70925010329693) (lf 70925010329693)) (lf 3195149)) (node (node (lf 121508719730837) (lf 9372062967922403770396) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 7674566187574735667212) (lf 4362592315) (lf 4362592315)) (lf 7047274597) (lf 3293521)) (node (node (lf 99517413499043) (lf 846775145363636232) (lf 99517413499043) (lf 99517413499043)) (node (lf 876611) (lf 6936696429023057936404) (lf 876611) (lf 876611)) (lf 2007219) (lf 1035935126880305176)))) (node (node (node (node (lf 1204357) (lf 139651064365182) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 16577036300) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 127553281785876) (lf 6375989319) (lf 6375989319)) (lf 16712114357)) (node (node (lf 9961593105864873598986) (lf 105563585773596) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 167130062790702) (lf 936847140595564592) (lf 167130062790702) (lf 167130062790702)) (node (lf 68725987057749) (lf 936857579513495594) (lf 68725987057749) (lf 68725987057749)) (lf 17114816735)) (node (node (lf 10671595667) (lf 139652204838996) (lf 10671595667) (lf 10671595667)) (node (lf 1531963) (lf 7305631303900850290696) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 9445723872015111913552) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)) (node (node (lf 122606218043535) (lf 1008905284121002036) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 7674737324360576057356) (lf 70922862567473) (lf 70922862567473)) (lf 1925347) (lf 3260781))) (node (node (node (lf 2483200005) (lf 963877535526600768) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 1112497969141694478) (lf 97318121824393) (lf 97318121824393)) (node (lf 6241820693) (lf 103364830920736) (lf 6241820693) (lf 6241820693)) (lf 136905641238713)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 13959618640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9298167940976811344028) (lf 8707854091473201627184) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002361)) (node (node (lf 51129505521685) (lf 6641530511643681980440) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311925) (lf 120955406614536) (lf 68723839311925) (lf 68723839311925)) (lf 15504007331) (lf 3309873)) (node (node (lf 106113677910173) (lf 8264979113515059462196) (lf 106113677910173) (lf 106113677910173)) (node (lf 7121298999747529801888) (lf 7305577264003856629774) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1925295) (lf 3441021))) (node (node (node (lf 11208351879) (lf 1117010368419266646) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 806234503990509600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1108003719927611542) (lf 8707755003485306273824) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816731)) (node (node (lf 7822230218758660702340) (lf 16912842876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 1044943977214443590) (lf 1515699) (lf 1515699)) (node (lf 140202699612375) (lf 122059079008326) (lf 140202699612375) (lf 140202699612375)) (lf 17248821441)) (node (node (lf 14832345237) (lf 9150593950447406153752) (lf 14832345237) (lf 14832345237)) (node (lf 106115557073053) (lf 7305550241306580729868) (lf 106115557073053) (lf 106115557073053)) (lf 1099008067021611172) (lf 3350935)) (node (node (lf 2885984291) (lf 9150593983432754987092) (lf 2885984291) (lf 2885984291)) (node (lf 7047094343) (lf 129751902421006) (lf 7047094343) (lf 7047094343)) (lf 1712305) (lf 13087801408))) (node (node (node (lf 352267) (lf 85772107743256) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 1044933530847346724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 991329) (lf 122056797306916) (lf 991329) (lf 991329)) (lf 139104664527037)) (node (node (lf 2214797333) (lf 105565599039546) (lf 2214797333) (lf 2214797333)) (node (lf 4362543157) (lf 1153049059969204328) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 129757942218856) (lf 6510338081) (lf 6510338081)) (lf 3326221)) (node (node (lf 34636831121423) (lf 954857689606422558) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341791) (lf 7674584201973245181964) (lf 4228341791) (lf 4228341791)) (lf 8121032805) (lf 3195229)) (node (node (lf 99517145063557) (lf 1112497968739041288) (lf 99517145063557) (lf 99517145063557)) (node (lf 1794253) (lf 8117288049742616723476) (lf 1794253) (lf 1794253)) (lf 2056419) (lf 878307490923020316)))) (node (node (node (node (lf 1335431) (lf 878307492533633076) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 999897532962947084) (lf 15503515783) (lf 15503515783)) (node (lf 6510223439) (lf 8191246162823429537812) (lf 6510223439) (lf 6510223439)) (lf 16443547861)) (node (node (lf 11678236815) (lf 125354795368476) (lf 11678236815) (lf 11678236815)) (node (lf 12953460909) (lf 12617932860) (lf 12953460909) (lf 12953460909)) (node (lf 12839492374438441861204) (lf 1153035862406725674) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 14698127507) (lf 136354475212896) (lf 14698127507) (lf 14698127507)) (node (lf 138001528627387) (lf 8117306057544056471560) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345474257) (lf 8707908152260916215888) (lf 141302345474257) (lf 141302345474257)) (lf 3309861)) (node (node (lf 35736342749209) (lf 1135009372222488634) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 8707754992490189996044) (lf 70922862469153) (lf 70922862469153)) (lf 200119438647402) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1116999922857476160) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289445) (lf 999897533097164814) (lf 128104984289445) (lf 128104984289445)) (node (lf 120960574963860) (lf 8560136014899087638560) (lf 120960574963860) (lf 120960574963860)) (lf 1121531563521933496)) (node (node (lf 83418980840616371656237074) (lf 126455112319016) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 14899634270) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826911) (lf 122058407919676) (lf 1826911) (lf 1826911)) (lf 17249067233)) (node (node (lf 33537050976269) (lf 810742501127651352) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696767516) (lf 140746616209416) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 13134604257418583777378) (lf 3424565)) (node (node (lf 123708011454623) (lf 8265006138411358617658) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 7674566188674247294990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15772475567) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 1117015865977405536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 891811143248035872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120885333) (lf 8707800039481580060704) (lf 8120885333) (lf 8120885333)) (lf 2072701)) (node (node (lf 5838725143) (lf 105564793733166) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 1153030364848906310) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 120960238452816) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3318163)) (node (node (lf 88521223348365) (lf 1008900885000749084) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971869) (lf 81373255860236) (lf 139100905971869) (lf 139100905971869)) (lf 15638257863) (lf 3522881)) (node (node (lf 1017911383462019235) (lf 9150621013826612281444) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7047012361) (lf 8191246159524894654478) (lf 7047012361) (lf 7047012361)) (lf 15638077617) (lf 15033983072))) (node (node (node (lf 147336437276682) (lf 98966247473176) (lf 147336437276682) (lf 147336437276682)) (node (lf 26941189349391) (lf 1466410) (lf 26941189349391) (lf 26941189349391)) (node (lf 12691900407449786155032) (lf 8191246171619522560036) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 9445872513900345131196)) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639529) (lf 7305541231908302716936) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 8191291226307494019142) (lf 6510321745) (lf 6510321745)) (lf 3260687)) (node (node (lf 10805829775) (lf 954857690277511208) (lf 10805829775) (lf 10805829775)) (node (lf 12953575599) (lf 999876089398771724) (lf 12953575599) (lf 12953575599)) (lf 16712016103) (lf 3342685)) (node (node (lf 8412526040113757855906) (lf 1044933528968298504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 7674584206371291693076) (lf 1925339) (lf 1925339)) (lf 1728691) (lf 963877533915988008))))) (node (node (node (node (node (lf 548869) (lf 1135014319756378152) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 806225706555179020) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 103364025614356) (lf 15906611405) (lf 15906611405)) (lf 8121131061)) (node (node (lf 112161730035853) (lf 136349643374616) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702671) (lf 127555362160682) (lf 11879702671) (lf 11879702671)) (node (lf 1810651) (lf 13288128554) (lf 1810651) (lf 1810651)) (lf 2089087)) (node (node (lf 101715631349897) (lf 136352327729216) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 7305550239107557474312) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313249) (lf 8560289158177139441734) (lf 70925010313249) (lf 70925010313249)) (lf 3277077)) (node (node (lf 122606352326799) (lf 8486529186987256873000) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 108861046964236) (lf 17114325179) (lf 17114325179)) (lf 16712016041) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 1116999922052169780) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 806232303759261710) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698586323) (lf 8191345242015231868948) (lf 14698586323) (lf 14698586323)) (lf 1040503)) (node (node (lf 1220755) (lf 117658348077086) (lf 1220755) (lf 1220755)) (node (lf 1482931) (lf 1044938479656304700) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 114361021104176) (lf 139103322218709) (lf 139103322218709)) (lf 70927023611969)) (node (node (lf 119857371906194) (lf 138553766936676) (lf 119857371906194) (lf 119857371906194)) (node (lf 35738222026805) (lf 8117360100739585015816) (lf 35738222026805) (lf 35738222026805)) (lf 1013431976714698912) (lf 3195179)) (node (node (lf 10625612834976808796184) (lf 1008922876307046484) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744829) (lf 8707800028486463782924) (lf 141300197744829) (lf 141300197744829)) (lf 15906676909) (lf 3424633))) (node (node (node (lf 4764803079) (lf 1026937276360065108) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289417) (lf 98416223141908) (lf 128104984289417) (lf 128104984289417)) (node (lf 1761367) (lf 127554087092256) (lf 1761367) (lf 1761367)) (lf 8523833403)) (node (node (lf 117108525703317) (lf 12081004596) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 15839158380) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364353055) (lf 8117459208518689669180) (lf 69825364353055) (lf 69825364353055)) (lf 141304224751809)) (node (node (lf 10478164998020239958036) (lf 1135001674298916888) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 103916399665325) (lf 9445624753240890982408) (lf 103916399665325) (lf 103916399665325)) (lf 134705812644005) (lf 3424567)) (node (node (lf 864779649745649816) (lf 9298167921729048674362) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 7305757407988951777294) (lf 1630279) (lf 1630279)) (lf 1941713) (lf 13087506460))) (node (node (node (lf 83572078723204) (lf 1135032463510175844) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915460010125) (lf 98417296883748) (lf 103915460010125) (lf 103915460010125)) (node (lf 991319) (lf 9445777888822361391136) (lf 991319) (lf 991319)) (lf 114852675792889672658419772)) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 1062963873282097232) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 122060555403356) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 121508719763613) (lf 8265096193911231774748) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298010295745849426076) (lf 6936696424625011425292) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9076843046387410583718) (lf 3342667)) (node (node (lf 10773348927598900822020) (lf 806234502379896840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 745551) (lf 8191291195521168441358) (lf 745551) (lf 745551)) (lf 2056437) (lf 17047249022)))) (node (node (node (node (lf 548899) (lf 125357413204068) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 135799081615372) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 114359142055956) (lf 5436465223) (lf 5436465223)) (lf 16980582645)) (node (node (lf 9961448981879698046982) (lf 11544002588) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 12013928496) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 15570108458) (lf 1794259) (lf 1794259)) (lf 14093889002893308837950)) (node (node (lf 828746454143238280) (lf 123159530176596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 8707529810309797806088) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 8191345275000580702288) (lf 70925010214945) (lf 70925010214945)) (lf 3178785)) (node (node (lf 12819095695) (lf 864786797510000686) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 127552744914956) (lf 1581121) (lf 1581121)) (lf 7181459499) (lf 3178861))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 12013649934) (lf 97318121824421) (lf 97318121824421)) (node (lf 8043744303020015894674) (lf 891800691847544864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639)) (node (node (lf 1220629) (lf 11544100904) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 16577511494) (lf 1482805) (lf 1482805)) (node (lf 139103053717661) (lf 129754184122416) (lf 139103053717661) (lf 139103053717661)) (lf 70926620958785)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8117414143935113560072) (lf 68723570860085) (lf 68723570860085)) (lf 1153045214430625952) (lf 3440943)) (node (node (lf 10625756967207516225560) (lf 1117015864433901664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557105825) (lf 8707863078881247084556) (lf 106115557105825) (lf 106115557105825)) (lf 9298226494919463764140) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1008923977362178134) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 999897533499818004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609976533143) (lf 8117459193125526880288) (lf 122609976533143) (lf 122609976533143)) (lf 16980599003)) (node (node (lf 6641530511650192507012) (lf 15033794656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 936857586157355078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 8191291220809935880252) (lf 140202833862871) (lf 140202833862871)) (lf 17249018081)) (node (node (lf 14832378013) (lf 9150539907251877609496) (lf 14832378013) (lf 14832378013)) (node (lf 106115557138605) (lf 9445669789237164769288) (lf 106115557138605) (lf 106115557138605)) (lf 1062977070778040484) (lf 3195197)) (node (node (lf 1008911880453079192) (lf 8412679184486756958292) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 126457193447558) (lf 120955809267726) (lf 126457193447558) (lf 126457193447558)) (lf 1908913) (lf 13087653934))) (node (node (node (lf 92369178402948) (lf 1135043458626453624) (lf 92369178402948) (lf 92369178402948)) (node (lf 1062952877965025444) (lf 891811143516471332) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510256153) (lf 108862657576996) (lf 6510256153) (lf 6510256153)) (lf 141304224719069)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 1153042462899437660) (lf 2023575) (lf 2023575)) (node (lf 53332690051105) (lf 127558247841886) (lf 53332690051105) (lf 53332690051105)) (lf 3244301)) (node (node (lf 121508719730829) (lf 7822176178857304195102) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 8117288045344570212364) (lf 4362592303) (lf 4362592303)) (lf 8121032807) (lf 3342673)) (node (node (lf 99517413531813) (lf 12013600776) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 87970862596116) (lf 876635) (lf 876635)) (lf 2056439) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 1116999921649516590) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 891811141905858572) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 129752305074196) (lf 5302181903) (lf 5302181903)) (lf 16980549861)) (node (node (lf 81605370723245044522893318) (lf 116558702215196) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 167130062790696) (lf 990890336124108848) (lf 167130062790696) (lf 167130062790696)) (node (lf 53332555767837) (lf 1062958370958917674) (lf 53332555767837) (lf 53332555767837)) (lf 17114587327)) (node (node (lf 12550660253) (lf 123159664394326) (lf 12550660253) (lf 12550660253)) (node (lf 94905178124558541550665770) (lf 8707583853505326350344) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490641) (lf 8560289163674697580624) (lf 141302345490641) (lf 141302345490641)) (lf 3293473)) (node (node (lf 122608365592719) (lf 1135006073687605300) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862567457) (lf 8117459182130410602508) (lf 70922862567457) (lf 70922862567457)) (lf 2056427) (lf 3309933))) (node (node (node (lf 9463472261) (lf 1008913531800387648) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 936847138313863182) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785941) (lf 7305757417884556427296) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315284712)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 16577593424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9298167940976811278492) (lf 108864268189756) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304359002337)) (node (node (lf 33537319477261) (lf 7822122132363240767512) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 122054918258696) (lf 68723839311901) (lf 68723839311901)) (lf 8634112179769926238370) (lf 3326257)) (node (node (lf 123705863954589) (lf 8265006135112823734324) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545776) (lf 7674512145478718750734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2089191) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1135024766928781398) (lf 13355835527) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 98417028448288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553853078) (lf 9445624766435030515744) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816699)) (node (node (lf 7822230220957683957892) (lf 17047060606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 1112516664597741638) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 127556637229126) (lf 122610245099679) (lf 122610245099679)) (lf 9482770506747171569856)) (node (node (lf 12684861581) (lf 8412471988117571960860) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472877) (lf 7674485122781442850828) (lf 139101174472877) (lf 139101174472877)) (lf 1892455) (lf 3375425)) (node (node (lf 11208532131) (lf 9371954912317672259668) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 140747018862606) (lf 5436399625) (lf 5436399625)) (lf 15906709713) (lf 14228676692))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1062947929356861476) (lf 1433647) (lf 1433647)) (node (lf 794649) (lf 127554355527716) (lf 794649) (lf 794649)) (lf 139104664395965)) (node (node (lf 1677893641) (lf 116560715481146) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 1153051258992459884) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 140753058660456) (lf 70925010329681) (lf 70925010329681)) (lf 3162383)) (node (node (lf 52229017165839) (lf 8265096195010743402526) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 846753699786473484) (lf 8523341883) (lf 8523341883)) (lf 66527500738601) (lf 3244381)) (node (node (lf 125906229469349) (lf 936847137911209992) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925325) (lf 8707583860102396117012) (lf 1925325) (lf 1925325)) (lf 2056403) (lf 107213927809064)))) (node (node (node (node (lf 1597575) (lf 963877534721294388) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1044933529236733964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 8117504222524730900500) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829)) (node (node (lf 95668115988614) (lf 136349911810076) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953460905) (lf 16577429564) (lf 12953460905) (lf 12953460905)) (node (lf 12839366271999406669852) (lf 1062971565098647594) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841377)) (node (node (lf 14698373277) (lf 138553498501216) (lf 14698373277) (lf 14698373277)) (node (lf 16845873339) (lf 9127149576) (lf 16845873339) (lf 16845873339)) (node (lf 123709890896033) (lf 9445795929609149972560) (lf 123709890896033) (lf 123709890896033)) (lf 3326245)) (node (node (lf 53330676293663) (lf 1008911881190768704) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 9445624755439914237964) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1639378441399517284) (lf 3424627))) (node (node (node (lf 11074117765) (lf 1135014321366990912) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 1044933529370951694) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 108862389141536) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315186360)) (node (node (lf 83418980840616371656237060) (lf 136350717116456) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 16577708126) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 127555966140476) (lf 69825498701911) (lf 69825498701911)) (lf 17249067201)) (node (node (lf 51129237020685) (lf 864785696656195608) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696718364) (lf 7674737322161552801800) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 13134604255219359170596) (lf 3473717)) (node (node (lf 106113677893785) (lf 8265096210403906191418) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 90169483231246) (lf 581699) (lf 581699)) (lf 17114685615) (lf 3506559))) (node (node (node (lf 1122313) (lf 1135030264486920288) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 936847139521822752) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 9445669802431304302624) (lf 5839167513) (lf 5839167513)) (lf 70926889492573)) (node (node (lf 10268893331) (lf 123156980039726) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 990906279244038224) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 122059750096976) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3547567)) (node (node (lf 103914654638229) (lf 1135001674567352348) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 7305577262904345001996) (lf 139100905906333) (lf 139100905906333)) (lf 15638257831) (lf 3547567)) (node (node (lf 1351717) (lf 806221308240166920) (lf 1351717) (lf 1351717)) (node (lf 860241) (lf 8560181040999756775438) (lf 860241) (lf 860241)) (lf 17248690353) (lf 15302418532))) (node (node (node (lf 1206980094170578948) (lf 105563317338136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142112670088899641358) (lf 108863664209962) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794139) (lf 8707755005684329529380) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 88520954929289) (lf 138550948364346) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 7674476113383164837896) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 8707800060372300988486) (lf 8657838173) (lf 8657838173)) (lf 3293455)) (node (node (lf 12819112095) (lf 1026915284315570216) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 96766418878476) (lf 12953575583) (lf 12953575583)) (lf 15638257833) (lf 3162463)) (node (node (lf 8412490009117514285188) (lf 1112516660436992008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128657491853506) (lf 9932455956) (lf 128657491853506) (lf 128657491853506)) (lf 9224480056518695862450) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p25271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c243812b0646179c32c85cb1b960ffc1dc883e9c2303e40d347158f361c5256ec1910ab12a8e3d6877493eb10dc22a492980260074710478d8a1606b22acc41308220fa4715855917c22f745f18bc71c621a442ce8bdb0f2a1e6c3bc868f1776146c71f468f87ce389a2acce2b08220fa42ac8cc9199a332c5518e110b3a38c43ca8cc70f361de43c68c370a361a3a3c6c41119920f9c28284a1025e04d470d8c088ab338ac2088e351c3e15645a189f5168e146c348868f89c2138c244809900a611522acce35082215647248e0f0f221eb4399809d04ee0a4c11585cb1a0d15662088e2b1c7a106c14783e91a1a2b742aa859d0f2202743d682770bc216e42dd87330ad224a449782950526082c2ac83710d1e1e343d487bc9c9338d4723c51b1c81391631784549c87052c0e64e418d2238fe24684e09c7b38e471d8e311a12388c5cc4e3b9a1a388c5cf4e399c1a004c04c4e35882638ac20883e907ce387c1f08b15168a38d42ce8e391681389e2828e269c73141409d8e378f2a1cb42504e298f5a1ccc7144e3596862d1c718c4830d2238c2719c41107d60fa462b8c511bfa1a4462784831c63144c2704b159776387c58a4e2b9c5638c2717c5151c5d38c62098bca9c5f10240b2848309c212cc25b86951c5b186433e4e2b87d233642ce87910f5a0f8470f8b2b0e660e54714c29504ee0272713c13b0941389605386849c4700ac7024c7f99960a3c5ce8e090f5a1ccc14a829704ee088404f801b002600740258b450056089403d8c7f0de61e0c3a98e21025e050c3428d029c430cfc157827303f538267048e1f8096026270ec13700f9386e0538e19891a049a70bc4ad1211385620480829c270f845a24e118d223332707c3e90b3a3422706c40902ca020a705c3e90b3a3152704c6ed0f220fa42ce8b45173a381e015807a9c0b0fa46f94e038c5e18ac2724e018c5e18ac26e4dff847e01aa6fecc551be22daa6fdc69109c137e602883ce9bef0a342e04df5844e35826f9cde500f50a8612f82a09be319940a18def8b3a37b6696807c9bd716746e8877a9bd30fcc6f3c2ad0556009a6f2cd2d0b39378e3c187970b39378627e850b18c1357e015822b1abd377e2ae83ce9bbb1e0c39a4ddb9bb6377427884fd1a4137766ed8d1509d2346a6edc4f30a1213fc6874dd9820a01aa03cc071006204c403c4dd780d2019c186810c9bab060c0c282f09ba700c403f8d2d0b3537463c187969b9f16cc1ff4dcd81d2114a6c4c62b070e362234cc62b0d31372e1a68dc98ca219f2165c2a9068e0b34165804103da029c0134dc7861e094a6e2c2a7018a0c0c1664dc38a2a12da3b3c76707e11dbe37a87550edd37061c083b68c7718a431d4dbf806201ea372c7a30dc918fe314863e9b7b1be46ddc7ad0f2135263148d489b730c446a44db58b0e36d26dbc3810d7e0eea18cc2a50631362e6c583a09b6b18a418786389b670b9c1dd4db183860ee26d7c0ed1807109422a475d8eba1d7c3db47b984fa300a39ec7a90e791d263dc87489b5b0e241464dab8afe084e10985669b53365c15c45858c52161431c4da78c520c3c30785870c7136962c38d8c9b33185c6cc4743860e0e0414f83b68dbf1b7c3a142b985460ae26d1c2a706a60bfc30d82cc8e431e743904da18b5615523adc75b0f4f1ea43d342d1854e0b426cfc64b0cf9367615382ff0599366e2d382009b33168c33e4d978e761e926cac1a91b271bb46c8c7ad0e21363e30d867e9b1b18a430a83050c71362e3ac873b8f661cea6c4c6570d31361e154862b0cae17fa6c2c2a705950b3e15382ce9b0732bc32f8ca8862f0a9418b4d8184e20d3c1004d7f8b1a16726bec16103a125064a2846d1281087e0eb821e8e0f1e6c3834d67884a1102342c487024d1a060bf817b02560aa419185ef05e10b2615382c88aab1a142f386808a9f18bc072842508a50ef63148d668227153c2f485548217044c16d810a87730ef416b83b89af7029c0934d798c3a152a360c6c107021a626bbc30d04a535d60ae8d73807a020a6b8c26b081600fc0424d6f860e094c3a3c2e5076d1cbe204803d02d6020a13fc27f05a61cbc3d48746879f0f041e74d6d8c520c3c31f44458c5e16cc1ff842b09aa195422982e70d3110f621e85eb088935962f385f7087509561308084849f093c16c8254929f35944a7895308b225526b5c0cb088135a6188863e9acf0c4431e4d659292254422e894a9293118c23689489ac7184431b44db81da136c1c684530bee1a626b0c0331abf01ec6aec2931ab71bb43d687329a47026404d806900ce03b41c4830d1a45356603a82589aaf1eac3924d558de21cb63cd87788dbb1b743964d538b220ffa6a8c101019d1c763c1871c9a9f12242ff4d4d8f5a1c9a697cd2f0e4d352e24683fe9a5300cc694807b80e201ea6a4c60f0c75024e03980929a8f091c0344d4580d2019c186824c9a8716342cd4d41847601a269fc0f3035134f639287ab0dd534ee02480929a73090c0344d25871a192c6924d3780ea024c1f482589a6b1bac699c7ab0ded34c607f82f09a5f1eb437c4d2d8f2e1e0c3794d2b880a0212694c1e50dde1c663d187189a4f14ec2cd4d258c56134c35b86989a4718b410982f0939f0c240df810c929b11b423c8463129a273c0f8c0e508a507a60f481f1004d) (q (ReplayFast.packedGroup 6 0x17d634b84e08bd317a42fa86828deb0a3c13986f511aa1a6c3a7855496bf34246f88d00960f0fac1f48b9f1a1a37c4682474f8802147c21146f5851e09cc3e688d50ba23264685855504fa120c20088c50b6a0ffa046c08d025e1bd42ac828f183a2dca393c65106451bde1e285fe84b300dc041408d8dea2d7c1c9833b0ab20fa412c8bf116f616743c887950f5a1e6c38887330ef20a5c37b827d011a06b42e8850d19311bde5bd840507ce2c1c01b808302b22f6c28084a084b30e4c19d855907d60fa41f382950e661cc43d687ab0f221c9c3a787750dee167419e8be119fe325c18a841904b2383c005848d011e05cc09481591a0612842838cc696bf0cec2ac8c4d1776382c3c887ad0e66174462b839516bd2c1e5bd8b07045617345ef4b8389ea03e40d84b7b97b209f464a4b5f852a09f461746f58676156437a812f187e04cc09d813716be2e5c5ca8b55014e1004243841902562e6428884b3096e174421c8dc88deb0cec37a839317061eb4399829507d60fa45f8859d0f2e1e0c379807d16aa09f45bd4bf197c209f464b4b8387d60fa43c886ed0b3a01f45ce4b73989a04cc09d8b729657052c5954b4789da1282392cd570f1d131e08282f086770cec263872502fa2d1a5b9ccfb0e5e306a5a3c12f0132006c0098b2b81060fd40934725867605f42ac84c706760264009872515fb10144fac14b01051c9671c83e907ce33fc5b98cfb0b3a0e3c3ca879b0ef212842738e42898f0cec2638ccb1706388c7028b2b005200c402587251811131e19d817d098d1c960808066898f0cec2ac872513ea04bc1478e09098e02743d6851f04ee1ccc57e81cc93eb27d458ac17d1c3d2bf61c7829493eb33fc5ca8e23167d1c9619d817d0ab2314c5f88e1f072a174471d8b46898f09cc46a85d10aa90cee2ac828f07d227d4392833b1992332c61b8cc5080a16743c887ad0e221f0c263812f1769131e2e88ccd073a13ec35884c703590cee39289f50ab20a3c57e812f18fe0e4c60e813b026604bc1f48cfd19fe306c67d8b150b3a00f4053848702e61e443ca812b0f5a1e6c18a87110ea20cec1578dec98ff313460ec405176b020c043803f04dd2bf62ac872513ea0fa41f38afd07262ed40b98c7f080a30743d687910e9e1dd4707859d067a0c546f184a11a0605642438083002a04aa60ec4050e221ccc0d381ad052a09dc04d80130096020c60e84fb09de05642e88d04983b2d0c0798151183931fe1c983e919fa33fc2ce87910f5a1c4427a81ac976b2bf41c985590e4a27d41f483e716e6101404c809d002609dc04182950e661eb43c887751c1e16740ac8d0309de12825b9c3e9176a33fa57ec5590e4a0a3c62685d10772315c1ca8895121205642aa472587d60fa457e8ccb1706388c702859d165600143c7804b0f56026c392827704b2321257ec9f507d231fc0978c3f072604dc099813b17322e745af8b970b3a029c34284870f221e540b9812b0f5a1e6c18a87110e661d4419d8297055e37b401c804115fa08945b94ded819e03c427a81ae98ff27d42ac83eb07d21bd41c98bf102e6314c63f8e0f0b3a2e7403e86ed0f5a1c440d68de389f6331e2e88d0c98ff0e4c3c887ad0e221ccc0d381ad052a0a5c13b8d0701e20e4c1f587950f2e1e6c3c187510de60cfc03e82af17322bf4277822501e62e5c5b98b5f0082029c0aa80ce98a70fac1f48cff1bde2e525f8c3e91c121eb43998295052e09dc04f8013003a012c5f88221051e0fac3ca87970f361e0c3a886f300fa2bf41128e2116e52fc62ce8c7e978f064404c4b6b880a02640098082962b306c7128cfa93eb27d466583eb07d216743c787ab0e4a06442468099013a006c13b812d062a096c64249f5832227d458a83930ab20fa45b5859d15b233fc202848d0132027400d801f025a0ffc1c1865906452ed62ce8b6b9c521e4258ac08b0ab231347058b150f2202743d682770e660a5414983950456315c2ed8c5293eb27d40978add186e2e0c09881391812331c5a2c1911c492b760c8812f15ba2dac099848d1af62d7a56ec12f026e050c09e8c4f1c4a2fc24fac3eb07d227d46658def170527d61f486f5072627d40b98add173a16743c887ad0e221ccc0d3829504ee03e46838afc95bb1bd41c983eb07d201f437986ed0f061eb43cb87350e22167414a81a704ee03e46838b4493eb1bd41c983e91c121eb4399829504ee027c00d89f5173a1234096859d062a1e5419e879b0ea127d670487ad0e660a5413b809f00960fac1f4807d13ea1bcc6f18b4493eb388c63f46f587d6382c6f68b6a8d1f1d5437a455987d2104c2ac8add17c22f1c2ce841308222f74347818117751a3e3cb87830de61e543cd87790ea21e443d68711082628d42088bdd02e60e4c3478bdb090638745aa8e27025e04cc5da818d014e00f44fa812b17c60c542878e2b867606bc15780f1019d389e1c987910f5a1c443c6c1730f1938761f58e1c95bb15640be8adc98fb1cbc60e4add8ab2104456e8191199127d63488483081205ac28984b313ea137256ec41115ba314470783930f221eb4399829504ee31f45a18d078096026a63ecadd0822314470787950f361de43478d0107261e443d68733052e1c445698d090ab205cc1478e23044a08ac5cc8c7d1a0e102401f8e11025e04cc0448c1d031e) (ReplayFast.packedGroup 6 0x16743c887950f5a1e6c3998751052a0cf413b83150d63027c00d812c8d13103c70f866507b62d22320c01d03fd11562e583dd1a210de660e808c81b706ac0468415081e0fac1f480db02f3343c5d18df11a31036e0d5808d082e103c1f583e901b62d5c5f28df117d1036e046840f03561ac41c98b7b0322023420781ab082e1ac43598393082a0a3c04e828b04e61e5c06d83b90aaa268433086651a29036e34d869101b61b544ad40db82e212340538e0309ca04b415483230bee190422a80db05b60ed44b989a306f2189c34481790f7e1e1c3864797891a2d12359c13702762e82358c3eb07d2317462c8df116d906ae4b2880d0a5a02340d58417081e2fa41ed8b4d0957064470f41ab811a2594255880d051e0ee460e83930906139c20b840f07d21ac45f586610b3a1e443ca87ad0f361c443e187510d661e5c0b984d1035604bc0998bb7014e00f409583151c5506ae3cb817309ce06ac0ac846b12c51e5e3cb812f026638945db479798360cf2358c08d12ca203460e84e70f2e0644099812f0726120c046840f07d2380c57186610b3a1e443d687c30d621a1c2728685015a02ac22a4ae39c4a30923cbc08d12ca12ac4068c1d081e06441c98483051e0ee42048e1f1c061e5c3fa83ff1b9e16d42cb84e5013e014c22a85eb084a19f425c4797872605ac0858797169e03e443f480d811a25942898c2e8957139c20b840f051e2b8c28983b909562d5c5f48bbd17d604dc1c988950f2f198470b44ab881e139c57185130f2e0e4c241828f03220ee404e84ab025e04dc0998e2516c112ae139880d12b616d425583fe95c7105c20a840f17462f9c62d81370726313437986ed0f061eb439a8711052a06b413b8173013925960468417082a103c14783e917760ee45f9840915c62f9c5f48bbd17d6120c1c986610b3a1e543cd875112ca04bc09984b709662edc30c80a70cfa28e6328812a92cb1054207841717ce120c51b8a3908120cf418a896498370c540ac812895c72fcc204828f0772105420783e91836346c68c8c5b0cc20e542ce87950f361d44571812f026630dc6108487007a029c2598089025618646e54ae3882a103c19e8487062a2b8c570840912cb05644b287f5025612cc1ff80ad0c322d7a60dcc1b081e338a60dc3e9183a0e4c627859d0f221eb43998c1a989f103c3308ce4983b103c6204bf3882e103c1f48c1d17e62d5c5f48bbd17d619846f28e1c983b105420783e91a3634643308de518992fce2418b4496f730745d34b4583222dea3cbc3e918ba317c5b686610b3a1e5c3c186f3189e04bc09e8b4517e5313e1f5807c989b10542078ba31c3a316a61bc12f090e12da5ddcbbb011930be20a840f19bd2eee20b840f179a10542078bbb19bd307670e86f30f061cd460dc29504ee2e5a604c0e11bad300e27a80f903512fc607a802d01752f8e551876a97c3064470d4bdf8f221eb43b5408d811a32da381c405084510763d68702811b3364046841d0cca334a5ccc2e70769107620e808d17323364330851d19b52e665cc841c97bb1bc438a81b097b703d40d34bb58a222e662008422972b18bc6d74b4381ea02ea583c7a30e0912c61548322883b33440468411083a12c468086651a1112c60468413083a2e540c8808d082610745ca8e1f1c2619941f08b40883b10741478409176a12c251ac4831b8512c620e840908261044046865d096231445ee8393146a05cc0ac8487096e139c58389f5026631f2583c7170f061cd414b822107c22d0c025803700d128d6208841317ba387c1f08b42896310742048413011a19742418b0717c228d433084b0960f06445834b838c5e300a5afc5970b2a17fa583c483083a056456ec127002a38522acc159096d1076046841d17062b7420984110ab22e545cc8b0716be2f662468bd896bf0fac1f48b5e97b3061c37a4b998cc2198c6814add99fe199467d4559811a10745c1841315ba0e4c70e86f30f061cd414a8277172a15645cbc19101392e565f0866517b52e0e5ce8665172d2b761f583e91bfa313a4fac39303591076046841d13ea2b7432e84830a2a053c25b49f595ba1074668851507ea104c4fa8be1030e2dee04e85bb09c127d62098bcb030e0234330878d9c62336a20ec41d0ab22e546268cfd1c3a04dc1c984190de61bb45ec87830f5a1cd4388829504ee026c0258b83167d1566209841118a22f745cc83931c3a04dc37986ed0f061eb439a8711052a09dc04d809d009605cc7088b42883b10745ca8c4d1c3a04dc1c986f30dda1e0c3d687350e220a5413b8b7b189a026c04e804b02e6384459f441d851e104c4fa841d17c231545ce83931c3a1bb43d687110f1a15642878b5582e606b220ec41309061074046865d0cc21e3451a84b197c6144c7188691096236bc26e478d882627d45aa8bdf0726387437986ed0f061eb439a8711052a09dc3c6809c97bf2e7c5ddc1911c612d560c88e32883b10742098cd0883b107456eccd10822335220eccd1083a27d656e8bbb026e2d5220ec41d187e0a3c1c9889507721b54285889a883b12ac1478273083a233a2acce3107720cee13988ca811b32dc046833b0ab22f7c20285d10aaa2354147826f007e27d25efc405051e2ed60b28bb48ab315646684b7380460ffa37ac51b1bf50cee046833b0ab233445e584190de9))) (q (ReplayFast.packedGroup 6 0x1a4426e4c5381ce03ac0134c519a660242627c0971a5e3562626c65f0b4130de00d8066985f07546ac4c258aba0f2a611c4e9093d30860288026983f197c2ce4c1d84fa306c37c809298373534039858d04fa0fc40078d5897e72cb4032454183b215025f5c1491af52fa60258b4e97cf015c13b809e97cb075c01347c18e9a1f025ecc13f006201fa5e4c59d16c30fbc250479d82921e7207fc0ff0469252611a806c8f6701045b047b180a201a23d6c02b00fd1eae143809a8f530114048455b81f6040c17845418a82156c29b47a3850e02723d0c04501251e7e02b809e8f3b029c068478980f6000404947878b1a09f412d465789c20e1e32b83870961091602b8dde846b08d412282f08f07015c04c475f8126002c6ac47558096348a346c6211ad51a2e23c894884af01d412b425d80ea097212dc07504b518ce31286328c4f189c34642b58c4e1a2a04ac07301290a8e15182b4856f0a8c15b408f80e6023a04bc073012d0246039809080fb01c403e407f80e201fa393c2a90e4d1d363af874c8e471d7c391470b8ebe1c2a2f1c7a90bc51c7e3aa871e8e031d5438043f18f5a0fc2384c7870e111dfe3ce87888ee31ecc3d8474b8f661d2a3a9c7830ea51d963d187708db71eac36d46d98f561b623b1c7ab0efd178e3cf85e28ec31e842f143f18ec60fc23a2c76507e11b6e3b083f085a71d1416940118db6004236cc6d900212ef620b80731a752eee3148db8842718b41094bb78c5a36aa3a1c42d1b99161618785848d7f1afc3a146c18c561b0226dc62b09b52e9e3148d68974b18a46b143cb87820f2a217c3c3085d18f6314863c8c7318a431c46378c5218da166c2a70599159e316856687a30f041e843cd87820f3229bc3c50a6d077615581dc83e318bc0f844518c5e1142229c62f08a5115e317845696f71b0c6d34b7580a22db601d8d4096c30bc408182bf019d2d5e0288b4f820200e4033428185020bc25a6c0710b1a374a5a2c53b0b412cb6026804f05e101be204816504b101b6036801300dd090633284a0840b090417841fd840a005c0fe4aff80aa0a2404d4ae38602033a4d1c18b05e125ce20481590105259627a89f48493092417847759b221dd24b1c03b0486081239bc48d03221cda376c7ad0dd924a628c8422901b145c0c88e408f8732ec32f8cc28f37120c25947918cc2388a191c2a909220c8a3bcc0130ea305f404c4737824e1c1600d80988deb195434c46b38cca1672290c02b045601ec6ad829688ab356c14a417986fe05e40cc43eb973204221bcc3e907ce19941bc41cb9216240c35189068357141c250417985b60ed206dc5ff16be0f141ff408d811a05e406d840f082e2f2420a8ccf030e06aa0bcc0db011a105c20a840f02f22f9c0c0808d082e103c0bc841517ce036c0e5812f08aa2d5c1f58be50282386c5db4455825e04f40a18bb71c4a2f920e5c08d082e103c0bc8be9082a2f9c06d83e903962d5c1f58be50cca16743ca879b0ea2052c24681290dea0c545f5839506790fae7188e2e83970fac1f481cb1be22f920e5c3eb07d238c40e58bea82f3036c0be80db02f2026400d8013165505e606d817d011a036c20a840f02f211542908d0f02862e8a290c12f0a422e840a08e1b16c11486097813d02861aca22ac455025e14845d1813d1c4a3082290c737090638c438285208e6f04bc5d3813d1c4a308a382c3e90cc216743cc87050e6b1d5439b470d839a072418483b68e0b04bc14a8277013e006c0934521825e2ea409e8ae288ab387c1ca845515fe2d2c5a781431c622d2222ac337072a148422a87051c46050c689470597b22ea2290cba31c46346222ace311752388c68f41799c3e0234207841507d60fa40bc8aff16962d3422a8df11691115670f83eb07d238c45a781cb8cc237ba0bcc179011a103c20a85210396343c5d18d190cca388a0e5c08d02f21484207828f07d6072c6898ba700fa1bcc3c187350ea60a5414b82770442089404f8c8100260074710866308a9072e04680db02f21484207828f07d2072c20786610cca2f6468a4521881e10541f5852117463464711807d0cc21bcc68d87830e6a0a5c11585cb1a2d14862078e3119c6103c14783e9189e072e711859d0f221e543d6879b0e661d4414a829704ee0884112809f12522dd20bcc0db1c3e023420783eb07d2072c0bc8aff169237c45a64179811a036c2078e1f039610541f583e902f2023406d840f1c3e072c1ca84550a422f6468f4521811a103c7118ba90b960f745d24455881e11543328d1f0b960f7468e4455881e115468a41cb872a105420781cb169638c45a741cb872a0e3c20a840f07d61c345d18d191a36388c015852100fa197437787a30e0a053c24384b50d0a072c21880a1014e03c405d8c208e1b0e542078e3119c91a2611f8dd886f338dc2ce41ab9c3e0f6c59640db811a103c65c808d082a103c66f808d082e103c06d8be90322103c20b8be91c3e0f6c5a640db81b606ac0468417081e0fa41f3837907261a240b9870d17ca199409d859d0f221e543d6879b0e221d443bc833f09460abc21887bf176e02d40d347bf807a05443cbc0a701ad1c360c88689882e103c1f483e70e1a1a245f286650b3a1e543cd87790942139c2838e4117d51c36097813302761ace70d8c1e8d130e4c1f4848d0d12) (q (ReplayFast.packedGroup 6 0x4bc03e4f07827201f2782c2871ce93c0e1c282f08f0b029c5f5848f0d0a177668d843b01a1091e1238b3b0bba3bf2320c0130c81177e2bd88bc848f091c03685dd0bbe091c67c8cf5174e0f643188cd900a201a401d88bf022615e449247018f0a1c040484247848e17546714f0187b23362123cf011676091c1ef8cf49e03017c20d8ec29dff1dac20f427f86de09fa695c0371a553bf61f28cf49abb357403e4efb82c6098c0404ef98812056412c4ef7815605ec0934ef582c60202779c13b13e93bc616081fa9ddf054c5f04eed814a03f406a4eeb9aaa01f2774c27d01253b9e2a485430bfd3b967448bd89dc713ac770c411083d3b7e18180cb021d2dce248831f16e53b760ff81fd03b20b0c2ff4edb881609b40434255880a095276cc13b09de12041204ed7826e01fa70ec4810ec634cc2778d6302ee010c70e4ed5873a3b1a769c0ed08a53b460be8782992b019c1e680e51bad1df62508c950ef93b3e0c387829d9b03e443c4e999d3201f2765c40504b135a602c8d689cc7056473144df81c2137a764c021002e03524d3c9af08e6269a763c50d03613b16258812a9d872cec760c3e119c53afe1e083fe926b0acc49a4ebd80ae0f3275dc0e51c893ae617382d702212dce5b9812a9b73004c6dc4eb78042080275ac0f51101345e2f685e51a2d3ace43a8893016a225a2bfc57f079d3ac62048165010d3abe0b680d29d5b2efc5ea853b17a52676204816f01112666229845e932326444d08997064e26724c8c99113320cbc4c9499186560cd44c8474580ea1d12755c3e107b633424aac0cb12a93aa61ed8cd69d4f038c06f80269d4b104c0494ea395860f8c4f74ea18b720f3a739c67309692c3629d8b8e93b7089c1128b0c92ab18841674953808a023a4a8c6431ce619a423bc7710f751186230847712a211d44a9447788f611dc4ed446188c2119c23489549c23104c04a4b3f8c0e38424eac7490f5d274602c83ce939b0104067494f814a033a345ca9907b22a4a235c3d907be0f9459f44658a7629b222fc94f08d61a2c232845f13a91a2e4e8846f13b511ae239868b08d6273274fca41177a2b6274ec4351d3531460228c510dd53a6e09f8bd91d33355424f4e2380a20f3225dc0751c4512d625a83f509753a5e202808298fb09f414a87330e6235346998c7d1c2d3a5614a87330e621bb4699807b0002023a749c0eb01c2019a748c44909d22732747c03704c93a360b78263010d37966f2807e846b326411a4e8b886a308a744c76f083d3a1e0828e85857a033a741c58d04b9099620582649d0307ec0ff85811b191b0624681288c9f133c36085f703e108560138de7042a0bc2326c64d0c9e0ffa73fc013003a080a73ec28b030a027273dc0511bbd39e62048165096534b6019853b1a5939de32383189ceb015c04d4e738c860ad2738cc430cbe3122737c64b0d312d1e2408b469cdb120c1ff4e6b806601ea694c53b1a5139a613080889ccf0c5412d4e158296385212ac03f04a9382e7058d7a9ccb053c731c487096539862898c549cbf00f40b580889cbb123472dc1511af539660158e57827201fa72ac3151ca7121c0954e15830207221f8cd4d0dda01c42c683f100f611fc0028e1502553946396849c9c9f05240c08d7a9c9b368c0fe46d980e2075436c4e4b830e0262724c58d0a76166c721871f8e3e1e62721c1d503c934b62cd8d2d00f5390614980951c7f34cc3984e3d8016385a71dc303021938de6998e289c6b12340cc4787808a1e1c13e86dd0dfe023a3b3c7010ecd38ce13b825a9b9b09dc6e64e2f896219641ff4d0f9a1e13220cac19501311d162c6859b1ba21d12715c58d0db538a602484170121389e01e81510105382607c8e089c4716341f84e219c3e0e246834e1d8992111c1e64e1b84fa385e2c68d589c2b0c5412e4d37825634dc093475580a20f3c3aa83cc9c27197c28384a49c230be4319418f831e1a12707c4b70966186432685fe9c170e14095426584ca02126c8c17709de3642604cc0900cd38260228da68a6b085c29a81dc9c0703b422b4249846e0922140c0990502026a6fec303059937ee144828b05e137be22f81a885030e241404ded885a3912662c4ef1989378e0aa8dd9814e04aa0c7c18f1ba70ffc0958659096137360b9809e9b9302a4217c44b085d268e0c789a29b8704145964db9803a080269ec58d04ba34f403e4daf886a2d0a6d5c3c11aa5369e0bb84f51b23358c0d487150df935ae07e82f09ad3016c1784d63883205dc0484d41814204b269dc5911a9534de1c287269a6b0c0c0884d3189da1272691c27d03aa34da008c6dd0021347e38386f09a1b18546864d1d814e033c0f580269a37033c31080d09a33061c70f4d179baa387a688c0cf01a218846c24d0f87e21e02686c3050c75036601081fe81a7036400a80d29a17123c2ff4d038dd634cc6674d0182e6387a11ac23500c91d7e37986eb0dba34cc3af4cff8016024a67ecc9900d9321666786f90dda01f236cc6d9190933ee69a807e999f09f45de47a18f4233361f48d589997026402982f0999310942294cc7806e0212662c481093d32660838d30992f113c0774c238902308a64ac68f00fd3216375807e990313fc31889d498ff186433f4c7d8016023a62ec03f04c2020262dc05100cd315e0028d5898ab) (ReplayFast.packedGroup 6 0x33c17f81c699fb3914272456184ce3bd20c2c3cf0f0615840c28183049233f2715c0751c553f9622488429bab37f4166861b0969086e1e08e750f0606146ea821504363f8e3a183d09bff00ec0838dfe9fc30df41db4c5f872a317a3bac6650ee9109621281f1019d3f7e01089cc9fbb1b541dc455f81ea157a7edc56507a13f6623f84e09f9f00fc7e74bc98cca04ec5e4465b8d2a196a6ecc1511bb13b361da83091d993d762408f5c9f8704147e14fd78f1e00146ab8e169fab0dfc1aa83b49fa702ac0134fd1854e0aac1004fcf84ce3f32164c1ef06020d641644fcd82d202027e5c2a7055617b42fd854b04013abe01c80fd014a0342169c105057a3aba13dc23f04620bc213cc27904f60b4a7e4c4390bfd3f1e0a9812a9f8b03841784fc3857e27327e0c38506c93efe2c68c2e9f6b00ec11f8fb497cf0a540b98be69f7b00840fd470583221c140964fbb8b1a390c7d9c71f0b3d1dd60d88775094916867d985a09e5b102479641978516065c04f4205846608127dcc1591f6f121c25c455f826606c210fc55f043d3ed615f81fa9f673ec414b4deb9db219946f54fb19b761cca7d7c74b05a53eb6053815101a13eae053815313993ea624381289a1f12042778d0e9eef12347bb4fa7858204327d2c15b09693e8e02580371813387c6048d069f430e7414b4f9f827613bc76c877513e93e7609b81ac9bc7121c6f14f9b8a0e0e5c0d64f99809600ec6f340d9802a03627cbc2a70556080a62cc137028631620cac05303291ac60c886b0850301541404f958c5a18bc02b83d097db3e540a1813f17d93e5661c813d17e93e4e212843a9f2313ac2818c649f1f18b41e847558782012c6f387549f1b04e46624f8b854e0aa41b34f89855a0aa409540e781ce03844e64f8789f2143c6904f83814e054c7c14f85814e3e0e02082c101ad342e2488d0a9dc313e47704f7f8dda3dfa7c0c3f50b5f0ff42d74f7f8ed63b8a7bece8900fd3dee0c3809c9ef30aec0fe4f77814e04b27bacf7307a1332e6ea8cca9ee718bc07682f09ee314940e64f6181c204326f8c2c103f91136074844c8f0b05243c246d980661b6268ec0411a391e26209878887471aac1d1407180e237c26cbc2f91b2d1a4e28d86929daf00ac76b4ea987ca3aa2743c0391d0d325e02c8c969e97102c7b04eed80723bb2313c2f91e950dde1bb86269d1b10247464e7786ee39da723c1811c8d397e2048e5e9e5f102479746c58d8a2eea4aac30312a93dbe0728b828a8316542a047438c5e1d0a2c2c6110b093db6496890b0d5624ba69cc03b1a713dae07081989ed30e7414a44c9890213227b3c4310f391136072844d0bb91e7601c81010f390ea60bf83a903993bc60208ef09c4b05547124f65890e056c25c4949829a0c6c0bf812481ff252403380ff00d12526027804d193225227b1c181091a05340934f6184da02127afc0090e22107405d4f5d89ea112420a84c89eb705c44474f59862218ea3b7cf1d0ede3c1a7abc50b18f1325601b8051192938f6285841e8e531da4699876b1a9a09f471e8ee88e331c643944f558182009a7a9c0451ac51bde1e186f6831f005400c818e9cc705445f04e4f891a393a70ec4191c39348e2048e628e0305dc20c84ef09021c02666c12d014e05c23e0c03d01111b863708d330dc6353469147ab84fa3334774464780961eaa18bc3770c8e0c5c3e082b49b2f3d2c6cb8b3e9ea3029c0924be58782016c5f24f4f8c8a19a215cc60d057137f631080cb1bf9181630285770ebb0bf431947398e921ce21c1c38305190e8e17d8603065619141d1875d0ccd3d362c38d6c9e97181c15b4f498d8e0c2c6a44f47818a043279fc1671e7d3d1630786369e87191418c4f4184fa0a52628c41318a21eb279fc673096d189e32386269e7b0c0430f81f7059d18f630a863c8f431bac69986f30dba1e8279dc305059918f6182863c9e270c1430a8d849e03147c2594ec187820f0c75d4dc18fba009a35dc30b0d7637021f5c309037e0faa595c17d0e0a2caa604c38900ce01a47498c09020a083c1784d5b87ea108a648c2971ab601f21dec61307791a4e349818909c12b267808cf4848f3c4c7608b3b00a22b245ea83cf1e16091c65785cd0ba216e467a8cf90c623ce464888e09e732e9c6b6806c9e273c2c66c83d91e251c0638084c89e6f0c341784f1586aa0ee2785cce31e160f7c78a4f0b99c63b0459d82471e16178279ac4f1083d3cce04a8e3f05293c2e73d8f0a9e6310d460b4f2f82de3c5a796c159011119de33b85fe9e4f120c79344dd89121372795c057079d3ca602b80269e4f14442704efd83aa0972760cec10b9a3bf2792c27d1dd23c8e71f82929e2f00fc78b4f2184fa0a4a78fc4051ae93c76282841e9e3700fc13380849e330fec2e04f1784ce022278ac5cb19e934fe09a8d3e9e27173467a4ea180ae3a8473a4f1180ae1e0c1e68173088e132271cc1871c71324613e8c909e1f0c0c1644c7981ea06a2344c03b0d112b2673a8783071205cc13b8057048e32bc56383cf0eaa086c0148037007200ec5c88c1718f22b2403682211ac12b261238caf158e2b240788c99189204c403f86f30de2377438a8293052a06a4113839d0a1633d467c85db19c5091e1238ce307be173c67a4f0d80761ec2785c3d319b12f8e5f184a09e13)))) (q (q (ReplayFast.packedGroup 6 0xf545434a2584fa22c24fdca6f07aa29d24fcc3ef0945278e2fd85ed05560a9c130803f13c6152c101401180223a0a05ad0ad14b2289405a8a2e93c7098401f90248db7104c71a812f00fa1bac3768d330ed627ec04840b58db602d420982a91c6a04bc78486eb0de21bb469987150ed6293c5428173154a27e46f18f5713c52a962098f1c950b1fc478e89f8949f104c0228c5113f7358c0b987f11e3a42ca36dc0b50db61bac7848e348f5304dc03e46db882634cc36d87a913f602423d4c7a913f705cc3f847a98f5202d23f8c2a9055a3fba3d4c001055238d46f1812f00fe1bc438a8f5714911dce15482ad213a2bc236dca4d016a104c55c909f20fa292205aca13016a1dcc01b8c210db6012455546db806e3084699841305520ab40488d6302e61b6c84e8ad28db7104c699809102e6358c03983bf0db5117e130845e8db70aa4156812d08fe123436d8a850b1a2bc23b9c0b51a6642dc209877313f2011485c87a88ee7284c85b8e35016a104c2fc85ed05aa0b8c0a8815702121a0c3b9804513dd1dce699807305520ab40488d6302e604b423f848d150a27ec5528af1149e163433280f30fe21b6a05ad0b714261c3c05a8e35214605448528505216a34fc4f740b5a16e284c2fc85ed006e308471a812f02a2055c34190bf14922b1c28287730e1e0a9c85a8a9d0352199483680b511e543060ea81e7806a079a85bd0a1142528f601b8c20942f0f4c50b4a25a16e29648568a252182430c50e80790dda1dac0b982a9055a04b424690c514763b8c51e50c5882605dc83e8aea943b05cc15482ad140a05dc096848d1439430e5098a250262430a71ac2df05c60aa415681251c6a3e22861c0790de21c547ab50c1890e42c4526c3d3155528968608a250552378a512c40705520ab45038a252122121c097812d02e601f43758d331c5236ac52650c1945e292486089ef14262ae485a813918a143065098ab9216a427c7838aab1c6f38dc37550bf87a62b4285ec3d314dd42ee1ef8a3ea16f42dc54750b99ac605cc85950b79d1e42aa85ac2a9055a05cc0bb909d157942ce15482ad213a2baa812c23d2049117e11d845ea163101c6d550ada15a2a3a853d0a7215f0f5c55550ad8c8e42ae1f089eea1530f844f950a787a627ca852c3e113c5277e1f089dea1470f844fc4c2185560ab41e08c20a1430564848509f87820aac156803918411c162468704a13b1234096509b82b6424284cc3e113d5425e3058f4e8eaf19143ab87490631425647c88ed064e240a849c111019d42462438f88a11f034418180d6a11b3aac598508787c2421a7e3c0a7063e3f1a836c13b20d9422e05d800d1c2d422630f85fea10f0f7c59c5085826a2e2a841c3e519c1420618a8ccc9f9b00f47e64dd58606375283fc191013d41f62828ee4a0f70c540965067a0f60f5c833507b8c8e41e61e98b32a0ef12340c88126a0eb0c54839c1911eed41c60538fc6a083198482050678c8e419a0c7c40912e6121c0ac818ea0df0504836c665094941ae21a8880a0d30f6c589506787b62cca832cd4d000a385a2cdc71f0b35283e09f8bd9141e1bc2831c03300fd4186668905f87b2338282ec3df20b70f4c66b505987b230fa82bcb8f07b22e1a82acc1507b23032405c80b03c2203a829c03502660acc05c40e581ca115a828cb89209f0f4c5c34e3d8dda1dac71e41e78566079a826c3d3187d412e019803117f53f361318fcc941f1cb47454a0d941e2834178445f8076409210dc30b08bd060e0c1821aa02f05f480b5049825a049c0a684b0a08f134422946778ce64002336c66d0ced3e1e2828f86987730ec65c5045866a257a821ce8900f5295652a813914e541061cb833c847338d4095422f847208bc178503f85d60b640864219842a086417846818d02049a61dccc30a1e13dc61d503d80723abc06b82ad05e12d1e3318b46a0770ff425c503984ee30ba81bc66309491e6e288879aa06b029c819c149019d40c624484e4a05f0d2406b502d8be210ea815c1771c51370e01c80691b8601b2814c3850331408e1c2812685070a0c811502782a635ea812c2a7055607ea811c28505e140261148e429de3352431d861309712cae1538b2a9af3010416090091de200840ec8d7901ad408612f815b01b21a1280fcd9300fd087e02a821ea03b1a746cb501b81e23eaa80cc68703961a94353891ca02f05340e347b382921eca80ac16720210a861d782a0a0271cb425149ff847a3c324fec9ff13fa0bc2808c51f080212da807c05100c94036010801701ad30a609e814318511ece05387b2a01734341004de58cc204f46f2500984be37c2803c335118d1d7e3af807aa00b342c0965003889e0bc267fc07b0de61bac36e8d3319fe385a6bec1011af906ae09c865f03554006243815b096d3ede01c8c089f570b047d54c09809630226ffc1551f6d086e0258dff007634641e08f951f32086a7ffc16d1d5d37be22c8dee9f4b19cc7d24ffd809634e2358c48d0d613fee0aa8be09ce705b47394727829e3ea21a2c37b068a1c9a7fcc13f0cbe37927fbc9a30f3d3fd61ce81b09fe70f140ec80269fe313ec1ce81ae9fdf121c0964fed8c2e154a595c2ff05e1158601f8560857b0af406947798ef22caa7f5c65d1afd3fa6054843a9fcf05cc3c14eb184de3ac277ac0990036) (q (ReplayFast.packedGroup 6 0x3f4178827b03ae0804013861d0ded289e21e80a71aca346c7d5843b084e3b12503c5e5205927fe2fe85ed087527ae21a8cba93cb0104160820281c70384071809892a3376c48b891d08ba243a472c69d1211164e80c89208a6f164c29b48db890631545ca8e3091b3026c1c48098914b00ec0ff830104f62cb47e948918a0e3fd23e9c03f1cd11ef605a8ab28f130f7c56190ab13fe2932196c03906591ca615482ad02fa0524092432d854e0ab40809032829f2b1c0a785c9151d053e53e80b521562c540a78a13215628bc13e832d15860f546fa8aab14da151601d8c20865b0a3c17082df051a28bc13e82a911b60a9c46c814f142642ac73d8aab190a333c19686f9153a1bb47358544829f02d420582a71ae21ca46ba8a6d153a2924159814f02962ae40a088928ebf17b42fe82a7055a10ec06b473d8452089c4f5426b85560a9c01f826b03f51ca60b18eda8db70aac15683c11e51053e0a790908d0716442038e6c8ce309f473d8a7e833f0aa41538263033d11de13e8a88875f23e4476832f123d0d9e6df807d148a04bc6a8436192c627cc1f18ad4856b28fc1ea8a32833f0ebc1b040b586ce2b1c05a82ab054e067c15a8a6d1f3200ec1e08aab08ee1bcc6e889630486080429c8d4314f911de05a82b5033e29b47cc83f9154a01f40978f88856b02d485382451d45067e1e9819f016a0ad473a90a8856b2a9405a8a591cd61bb43b58ee1157a067c025907e833f2a9473586f30dba09dc7df8a7c816b1a0c05a82e105be0b54171819f056a281413e8a0c856b11dc15a862787a628ca15ac3df07c20ad223bc0b5033e09f42098a571c7a02d40cf827d14ae01ec00086da856b28fc73d89e0833f1a0c05a828f06ce0b8416f828d118a09c40ef8273064a0a9c46c82b50c4e1a6c0cf88df0d9e23841ef8d96833f1ca419280b5051e231415488db054e236416a850509f2067c46e83571b6e238c472909708ee0dda0cfc7290e6234cc39986ed0d0606940cf807d1c222812313c2b50e521ccc37680b5051e0b8416f828d05aa0eec46e86710c4d1ca63988d330e661bb43418a090f12289a338c683016a0e740d2807d14450ad605a828f0d060b8416f828d06ce231413982950526088415a86270ce23da4282909b15dd19c605a828f08360d9c2f0868305c20b7c14688c504e20aac1538a0914c6289c52b8a650b1a104c357875f11c200a42c082008c4f0d9c05a8627073a298c513849d14ad189e1b380b515ee290c545849d88261ca420f42b5816a0a3c1b3868305c20b7c14682a711b22314139832504e2077c14a82a911b60db4149869b0b9619c411587d3093a237c35e86cf0d92239447088e30c860ad4313873d0f791f4e4f283d50076308452e449d8d3602d415488db052a0db419288c5054e236416f82e3034a141424e889103320d7c34888e311ca19e630589508ce30d9c34180b514c22bcc50f8a3f150e1634209875f0e520014000841f033e313a24ec295033e22921b3c5c506ce02d414782df05aa0eec15482a70fa619e41b2812f15962a9403e86ed0ed61bc438a86f31bba127452c80b50a1e0e7420f8297035a06c4209822102e603c4030809d00da27821b3c5c307be296455283670dda1dac33884130de21c5424e80b515ea2bb451f850f073a04e45aa809c8ce3107c78e850f15dd0d9e55287d306ce02d224ec7d314b21a0c05a82e105be0b54171827715a6197433c86710a1e3da43998ddd154635343b68a55141a286c78e83e707d2128424e8c2f025e04d42188a0b1f0a281a52ac0b514b209dc3388f690e661bb43e98ad30cf20d9e147807d1cd604bc52a826906cd19c63e98ad30cf219c432e8a590d06288c577850502723c1c37886ed0e5a1dac25083e71e392b4e3e980b5051e0b7c13b868305aa0aa415385c30b8a0eec1b1826915a629e45118df515e92b4e3e982a9054e02d414782df05aa17141dd8365025e09dc52c86831ed21ccc376807d14252a963418a12931f2b541138a6e92c70f545614545854e429c2a28a6c8fa702d452c8a9d07260a3c3e982df05aa0ed42d588f48fa72a7405a8a59051e0b7c16a83b50726232a2a2c2690a8a258a341ca7d14b202d4147868315a61f4c5528ad9016a0a3c16f868315a61f4c16a83b5051e0b8416f828d14da2a74517826b0726263a56cc0b5051e1a0c56987d3147a42f46288ad9081e2a74517839304fa42d47994ad995b228cc20987291e3a42845684c51806e17ec2f682ab054e099c10181fb0486152a3e9c03705aa0aa4153804b1bd2379c12c80850fa61f4470f8fd50faa0c9c5368f1b15392b4e34180b515a60a3c17082df18a228bc146827d154a296414782df05aa0ed454e839311b9314652c8037051e0b7c16a804b1bce3d2c1da8a9d15e30e4c3ea4ad383be1a0c51e8037016a0a3c52c8ac7155616342078ad3145e012c6f48259010a055c1374ad383aa09f485a8049189d1a0e4f7868314da1a0c05a82d505c20a3c125822514b20b54171811114e90d9e16f82d505520a9c1b083670ce20eea341c0b5051e0b7c16a8ad3076a17e42f68d7114b22a741c988f521421a0a569c03f054e0aac13381fb04060b8416a80b5051e160c1294aa582ae38d2542cd2f1f7d29d607c8876931f09f44c748f585520a9c474c8e911ea0cbc4844a4f94fe) (ReplayFast.packedGroup 6 0xb941da81b911550c661ba8318828f066c057814689330c0c11c847505ca0ed40e2891f115a085e6fe8913060608e423a82e5076a06fc0e28dfd096a243c3688303047211d417283b70d360ed40df81b9045e37f424c821712f227141ba83310c8a0c643a68f510f6e0b343008984842f1b4424c8303047211d417283b70d360ed40dc82ed045e37f4301896f0eba15dc2b882170662328c1158b2f02020b342f5861f122e253210bcdfd060620b44e089c30c3e085c166475d8d361264301875d0f4a1dc447b898586623d3a4b7c96f130a0dd4198864513aa3d3a368c6d1047211d418182e5076a06fc0e28dfd1756226a368c303047211d417286d1076d2db636683b887672db41d989689757225c236889e96db1aa434f896c93bb32e44ee8b28948b249c2ba892a88eb0c0c23a81bf1e8d22662b48567130d11d611c8475098707147ee4475845e11d41bf81251ea21b043a18303059a18542618899113d130e23a837f045e0c0c09784c3038a3d44086498d807e020248cc4f11bc1245e09786c0898704bc23a837f1af608bc6fe830309860b346d18dd50bd617bc09281290d8200541fa808303e212fc65e8bab027a309a2f7c12f0bde35ca261c22f08ea0dfc26148ad88da24aa260c3f509c112fe48b84c1115a12fc45345e5998632f427b8cb8898704bc7a844c18982130c48c4475860608e41da8b2b0bca263210ec1b904390ece34e896a8503016c7ed41ff83ae07fa11cc22f1bfa0c0c14e82811b0a371411c8a451a6a07141d98d0d11a611d44674a45853e0a745b6864100a229146058f5511a61b2c6cc85f71d7624362388467121908e611c85cf197d27761eb8cb68503179430f9033018a03041178303054e27745958f5103720a0410e5033853e0a741818f0f0c822db4087502f827e301a7afc3f720753d5646a833111913d268438ce099673d44166498d859a08bc6e281b91ea1245e4908917098a22a2369c63b1e921b4c25a45df8bbe1f0c66045df8cc6198467545339672335c1eb8ce0847315a431e8238843b0dfc10e423999660a7c2ef8569047214cc30f85c90a95177e2b785de8473263411c4d7b8c560e045954cb3853a234a4eec37f1ea1263614f85790aea22fa4c4c13d1821261e4c3856d0af215d44c64987930e15bc2b98988930f261c2bd89dc84730a74468421d8472049210bc217043908be181837b045e3d546c2421d843a2d422f7c49b0932243a117c37b096232cc2f385ef06060b3415383b5045e370c0884cb3837206fc7af837b1af60fe4659445986f612c2064c0c1019237f45a88dc10fae3b0422c87d89ebf0c0c1bd82cd1eab179c25844959ae6226c24a88969ae722844898497123d2d460648f5495c708445a84a9f820235ca2dfc06d186e2b8c54f43fd87fa16fc27245978b2e0ffa79bc24917e5369e0bb8da71ebe31e2659c3f51cb52f7672c813917b931ae0258aff00ce01a446c80e31e6d226644c84631135302e44f8471112d2d46106802688af1e0c04c805308ad2c9e0178062963b2c9c6358c0b16392c9e5938cb3044a2d42593c22704522c9a816c53b19d140962028e269393409462349bb93760c9c4e45009805e40222cfc58d03aa167c392825ca04b312429d8c2a9feb3aa459c4fef80be04427eac5791f8f078463b47c182d21f0272dc4b1014e12446e9471f9c861c7c6a14e2f891a396c6ec81931e3638ba7d8c37f076d3e660248da69f2305dc63c4f85880a24a24d0c429084e04aa3e0c40b04da1f024cbc5bb09c5264e4cb89a10672264a4cbc3370666265a7a5c6450cce27564ea83189b530a9c18082f0967f0dfc0de81988c0f181c6d48b3e9e530894605c22b18ed08ce09c81311815087e119821e9e4706d47ea4ccb8a0a3e421d1c36d0745150e28a8cca83b3150c0ec4a45861629120cfc163033d382e0538e0a93c735c44f14dc9891237226f6c01312e503a60748dec94bf02d452f4ae7829e2b9a76ecfd11db9383e1fe8e0e8ca7194c1ff4e998a023a62788c0a71c16289a665c4831cf12a7e0368c371a2207bc06749eb95fe39f46654911880a24445d28c3492233b2c097819b006e3c446038c9501ea32dc3818a9f178a01246d38cbd0a2e14446618cbb087a27ac44089110bae33042aa865f122524466618cbf174e18c44884a9f83362a7454f8c089e2305447654d398ec63c423d5c3d3196d158e00080050f5514de0288d3883b307642b185369e3b0e746614ec7873a03e47634f0980b202ac1e680ed0d0930de00a8c369db704040af81c69d8b050c8314e69980a10d46544b0d961a2dc271eccd307b233a200ec015003601a200bc01d002e01a24ffca0713fe09ea708cb8b086a2d726dbc2e30bfa114a14cc299060e3f826cbc41701273c8c0494d9188162e926b9c0390f0931e627a8c789aa304d46c84d3f890e05542594cff89223f1a5e4c1311b2a01e25d2c14b04b12e562e086910bc12d8613e8cfe96ab33343604ad99bba0a52569c1691ae52af62828f1d0ed62a8c6dd8bc8954b14bc544c3b91205299601b8f4a83573c1c37986f11ba21cb460f83ef0355298613e8c1f1f623da252ec07d0de61bc46e8872d16c2167a52ac16d014e40bc6f14a4d828e1c243a04a458da2160431c4a3f8b022e92513c43d014e3f0c50389ff1aca00ec5968a270196))) (q (ReplayFast.packedGroup 6 0x11de5108af314822bdc23b8df514ee1354531856304420a4c39987310dda34cc6df8e9f16ae29422b1c03b1f95135623b839d1d2a05cc0bb8772853f17442e3826b01960d8414f8a2115e608dc52084771abd12566a1878f0f3234cc6ab868f056b158c03d429f945e27bc14f8a1f1c0e1bcc6e882b50b1a2a1a15ac59d053e2bd460f866115da426c553429f94260a7c6af426b84d60ad41b0c5d5151d0ad613582b504d62acc54780cb050e39d41b0440f8b3217240a78a9484d709ac2e383a687bb0f7456743d78e66353461743a78b32053c55943778b32053c15582a70442089c538803b1b3607ea135c0cb04d60dd458a87bc86eb3a8c559426b851e032c17082d504d60dd41298fcb02ce09c445743758bf6032c170826b0db6159c2f6854b05aa174431c804b1bce1f843ef87e30ad62b0a135c5ed019617ec2a58ac7051e0b8416a82a704d600ec1268271115e234446384651f8d09ae009826b06610d9e232827112fd09ae16a82e1051e032c12985ed0bf6152c2e88639013616e41a8822b04d50d4645f88bd0ad622ea198c0cb15850bf61108fca856b191c54742ad8ba2387c77c85ed1d9634ac16a828f1e4617cc17182df055a00dc0258d07042a18e42fc867b056a296456582fd15710c662b7886485fb197c1ce883e856b3b2c2f685fd05c63c7c68c81b70366110c4cc42a5947a0ad2135c2d505c20b8c06582df13fa17ec2f6854b130e22642dc8e74846f053c4fb85c71401059e79482e105be0b5417189fd044e279a088c5fb0bda09ac2a840cb8b9e170c2e68ae70196172c0b38237022242641f08a030a12278424e89e882230444853855d00ae36dc1e84111816a170c2e785cb0bfa0b8c71c8e4b1d9e061c7bd80130b7639142fc85ed0cf613944cb83f50106058c6d88110846f1734559416795ce08dc1528a9514322ba44fb8a370056381c37986eb1ba2377469982fd07d2381420c8c1f0cc22b8456f8cb904723da414a895314be0e3c0b9851502ce073217ecb6115010a964ef909905fa0a9401583d71466104c5b08a7e854b27844f9804905490bf66ef804307c20a964f089e9082609f47748b6120ca1be211bc24513de42bc55940cb8b86173457385cf01963ff401d82431fa214e473d8a8f046e08e4313829f84fa29f211cca3704fa2a0211bcaab145e29f45de8dbd1a8504465658a8f040e2a72065c5cb0b9a170c2e780cb006e04440258e1f0f7a37a403381b304b104465738111196228b454a8413016a01bc54b865f0a06107c3b58dbb0b3a163453d41119cf6044210ec8f3064e23fa103c39511e9044657382e105be0a3408880b500de081c5218a33145628ec207858d0a06307c5ef841e840f17e42f680b500de19ec1038adb0ce22b4432f88e2840f29f40fb849d14f2140c5394111959e29c41038a80819739ec2e185cd0b96173c06581111565081e0fb8a368223284c1388ae70222012c3e68de68223044437986ed0dba1dac3138413083e081c2848cb0840f0f4c5378a7f0ce23efa0fbc27d150a333a088c0b5054e0ab47358366819739ec5738039005209c40658ab3016a2b2c5248a7d0b1a37cc7fc8de50cba2ae454e81671f15032e50b8a188193135437a40c1923a247c34e8920803b032400e80c1046e0d3c76f8330803b0324065811102023cf40dc835106820074092411181920c0c7d38955074d03060658303038a1b5406081f7053e160c1dd82e504990426246907081bb1a7446140c181920d3c1a8888f038a08e411b80c9069e0d4c06089b308e226aa060c23701920d3c46984710daa071411c823701920d3c1a0832512fa26a44cd82fd0c8a03744d6869d0182124c73b874b0f760ddc25e852881bb071411c80c906820d3c4cd82a5046e26a431286d5064a0c0c6bd864f0212081c4d2897506ea0c6406e8fae8183071411c80c906820d3c4cd8645046e26a430186d506a20c9418189850f5e1d2418c810d022225d406084951dde0872084c381038a134c24a869919fe0422299c3810d3110fe2368b69210a2d72162c6551a9d032e1d38edf01920d3c1d38955019618841628303054e07fc08683a5193217c421f41ff807607fa24cc58d14c112165e9849d191d11ae235853288eb00dc040446d88da30440988c4288db04e409f8bee828f00c40a343a781920d3c11b88d308e22332117c23b045d08de30a862901920c0c153863d0c760ec41d3810d02222cac11b8dc28663233c469846d11990b161818331038a08e42d780c906a20b143698499090612140f8834f08e916be19881c51c75126619881c501920d041819071021912561bf8b3f0c8e0eea23ac90d11a507fe11881fe866303241a0833103721c9a198c0c906a20d4c25a82398606032c086422f8076190403442178bde1252106c4c10b5e13820a3c13f17b2347c05f410f87e62b8a064c239060611d417283b5038a051c0648f0f0462043a064c20d042203220a3c303047211d417283b5037e06e411781471ea2368a0a3c303047211d417283b5037e06e411781470c2a32ca0a3c217028e08bc47e8303047211d417283b5038a08bc23688f8828f085c181823908ea0b941da81c50da20edc34d81b90932126c30483310c8a26143da87af0f6e1e9c3a4870b028e0b3430f83190c0211b44b8860512f5180611c830308ea) (q (ReplayFast.packedGroup 6 0x7e4013472785b636ca385c959208a256a36dc48721611b4e0698fe9019d193e5078cec8467193c1198137027604cc5b142a58d8e0a92368c48b1dcd1a3e1f28b328d1710642408c1c84d70c3413546718c96183c35a867c8cab12bc63f436f8eb60dba327cbed04662d640a08b6e88df25042378479135108d616b82d905aa0b7416d82348c8b206435588168c0b3ed40108fc283f708fc01d806d002e0c0c0fd42338c8a08cc3028b848c8b2fb45b34639809a3f4a313cc5700f518961bf837d0139187e07690468527163414945bf807216fa1b7c36f074112de24184b68c2b104479a460b85fe0d3c1db460781f60072302c13502762d6a283c1531d0d10de283903681b710dc21c80da8c0333ac8168c728bfb0e4c09b8c908bf709f45b0858d000a00046ac8d2f1dd117ce6548c8b190a2f3a2f8c6f31cd509ae107826a8bdf104c82145ed8826142482145af923e167648e86ab1205160e7448e6a8ac716dc36b454d882213dc821450f8cba28d226bc27d1ac10f2e317862d0795135616d82d7033111de17f83070401119613489e485f30be4303445f8cd619d437b43d78902197c698429387ae0a4a207c61b05990f763268e2c87ab0b9416b82528713135c7694377818a3c3a1bac37f03310826104829104590d9e2418f3e86c3143c2818c38845f08ec117801700da07ec30f8dc486a313ac772433182aa121c7128e0b03310cb63a58f42815302a4020816d058210dc06b42fd85fa25b4353896885fb1a94357896a85bf016c2b283ce859f1204626865f09da39443ca42b59d4e0432156c58d0d650aa601f8082854b0c2c31c429f87021bd2135c3891f8909463058335056d08e63098f58846f185479d42118c2a0c1416742079d4e00720cfc6131acd059e10881e8822304440bb87f1147504463f88aea819713bc26440938196024c0cf85990b8e053c11b8ae507ba067c13580930b92032c16a82e104a604440cf85c70b32053c13580930b9235c40658a9502ce2b942e282d50bda18e41708253040e015c04d85b906a1081e54a82e105be08e41468206833f024c06585ed05c20b540cf8ae7046e17542e882530c722bdc5798a9b045618c445f4207930215d44c1419f840e17543de80cb05aa17b410385d30c72024c13585fb0bf20b840cf89e30cfa09442a6829f054a14ec1568a7914d6198446042a585520a9c47788fb11a2249c492829d065e0a9448242ad85520a9c2bb853b11fa23c4495832f14d50a7e1538af5154e31dc33088c111e60784493420781260cb404980cb04d61744198840505aa0b8412985fb0bda081c14f8f1b0a9a29a439e853b11750a7e65885f90bda0b7c16a82a9054e0edc33e8a8d0cc2087447a420785aa17b431c840505c2094c2fc82df054e0a7c78d83b70cfa081c11588bf116622d44608335054b1aac661429f8bf617b40b3854d117e15d445d42079406081c4f6409381260d84049826b01960a7c4b18093081e2b9c2fd80cb05c209ac51e85670bda0b5454a8ae50ba6117c31c854d14e214ec49188d1124a0a6c2b88350853f103c5738a3d006e17ec2fc85ed15262b5456785d308be02d456d854d14de01bc77d853b15a219ec5508663124d024e1358a3d01960a7c04582a5012616640a78ae5159e08e41bb80491b2d024e51e8037055a023415a808b051e0b8416f828d118a024c17e826e856b022c11c827d06cd024e3e780930086379a156cae7147a17ec2f6854b18a20ab44c78ac3044e0f5453842ad851e0b54170824d01160b7c45d8465051a289454342a5853e022c14785fb01960b841358a3d0ace17b416f82d50b8e174431c854b054a093414682ad11620d4413e8a86855b0a3c16a82e1049a17b42fd854b147a159c4c7898715e62a1c0fb8c76854b17b414785f905be0b5462883b70cfa24441038aca853f09ac065829f156628bc16a85ed0ba218e46958ecb0b8e0a3c01b8e1f1a0e0ab40258f230b762bdc6f387d50fce1a943f1429f816a1de4152426b819609ac14f82b5217628da15ac2b5053e284c1ba8ab304fa053c209858d16c200140008d591a5e3a921bac29f1502032c1b3c3df150d0ad615a829f065b032c1ba42b5853e103c57380cb151e284c15a832d15ca2a042c68d2d16ea29c2196c789158629b4696858d14f90ad614f8ae701960ad42c68a4f15010ad614f8ae701962acc3c489fb1a5a2b0a14fc0cb0baa171c14f82b515362a64508868b14f61634696854514d10ad614f85d10b8e175413580cb08ee0cb41b3822109aa158c517827d05261ccc39886ed1a9a34cc15a456385522a2c52b81ab073a2a0c14b87330dda01e46f18a4689ab0b8416f82d505c613521b3c0cb0b8e0a7c2b1836689ab288c5028a09143a0e7463e8a0c892b2ef471f8f6886cf032c13585c70ba20a7c23b836718ee28a45058465092a299a1b3c0cb04d6171c2e8829f08ee17b42fd854d0baa2b0c1138366865b11dc19682210ac613542c18a1f044e282a2c1c59d0de637443a785828b3b39ac53645839586089c2328c4d14e5135657a822714f10cb623b832d09aa1d3c2c18a4315de294c09f8d5d04fa2a2a2c1c74f0b061bcc6df8a488b0737446ee82930b0628ec13e8a828b07197c6bf8a7c89ab1d3c50f8a2305aa17b431c85f905c219ec50d865f1182235412681f31489) (ReplayFast.packedGroup 6 0xb9412a8553078a12b42218fed09a72164357886488870f141e1862909a62164353844310d1154e2a883590f8e09542a988670d5a1a8442c88690952133c423845b10a1154e17284d30fc609541728551078a154c30e856d8d5611c4425456788e220ca1acc3590aa302143ea43598f8e095417285670bbe15b41ac85510aea097c6c1839d1ce2057c1338585004a006400f82470cbe322c5c58c110be62d3404d853904020c3c2c38db5041e345c12945518aa209522c2c3c119b2197c66944cf87860f04267457585ca134c12a86a10d5a19741e183c1048e197c6698c731e9a15d4300857d0b0a07843e787ff10060f2426787fc8b0b0f0c1e08821105620941e484cf103d15d61e08cd30786216443488010aea15f443183c9099e21422bac019003e33a45d3822900ca2cd22b6c25505ca15d42b684d30b0a091c2c3865f18e640b4407458585ca0954123865f18e60b9426987f71a1a202a2bac2550d5615d4409802500323a022bac025003215b42c28da5040515b612a86ab1025159e3e387e505ca15541af87cc8a8f184c42583c307823aec22d885689a70f14308855288ef183c325867a8887024c33686708673186422042d9949219b214ec0250032185c19c4085810a0b641dc83f900461f3478a857485330a741dc40858532110c185857d0f9a0a7423b80850d763f8478c44778f9a0b94221829d04e6009414c85810032161c6c044438f9a0a74172856d0886155400c8e0d04e5110e14e856d05ca0fcc00c84430e7a070c0418272888715b414e809305320b9412a83f3004a00641e184770d3a18ac1c086bf076e182c16d830904e635d4706826f0402151c37b84430d2a266223bc2470032007c1e084c300ce1f9433089dc85330a6423b83550f9911de14c87cd07f2008c2ba435389a6362214cc29905b30a743e6429985ca0a642dd8fe106160b6413987cc85b30ee412a83f30032020c7068db10aaa1a7214cc3c507820b642b3829907f6170435d847706a61f8223bc2e50532006400f83fb078a0f0416c85670b820e041db830900ca091c12a8025197e32b459c86610f961f94794864b1b3211da14cc3c50782084c14c47c5900e219c7ea88288d3b1f143eb88610d3a217a3ebc6a30d5221ca3e2c86f10e21a7c42e474787a6329222fc45f10de1abc42f45a790e21a8443745a39952322c13e8bce8af715ec651839d186915ee1ca8397186115b61fc80230ad915d61a1812a85cb170c17245518d561f8a22fc6ab0d5a2172172c5c705ca33841e0905a85cb17242b485510f8a15ec2d588130aea0b9216cc2d90e8d0b962d1809304aa0f141e088630c5a159c2db845f05b20b9443483b70d4a20e22bdc7c50fae169c2bc857b10c9169e3e285a7102615ec3ebc7c50aa215a412a87e1078a0f0410985b7100a201c34e88088f8b15a41e283c10f8a159c16c863e8f9f201c35088088f8b15443f044cf899e11422b6c34306aa04aa2abc62b0c961bda128c2f504a10a6614c86bf1e3115462a88557063315b418c45579e9a1f142a8c5a70aae15a42a8857304aa18c440247bd8fca1f8c35587d48aaf16142d385570f791eee3dd880686a70d4c3e54551878a009400c8e810c2215423e2c56d0ae620023d7c7af10d91ef6409856f10211eee3fc86ab10091ebe43586ab10751dce1e087af0ee51ede1e98b308f5f0f0475547a59d561dce83c8b308e972084353882a8e930fe4011812f02551cce20b85fa84ab09543e645dd882e1d222b8c3d919ed0dde1e183c10fc611e423187c51d761f621a9c5710fc509561bb874b04aa2e4c1e08cdb0ee605cc1a98bd70e6638a465886f904be1bb47358c7a86a70f0466d8acb00322b341a98c090bb91dce1bb87730696008c1fc812c8f130fe476084e48ee70ddc3a587c68ee30f4c672474b84aa2e4c566835318962b2c1f9813902621dc46768c190dee1d2c21c8f648e670f0466d82550e662e4a3b8c3fb07e604bc5b947498bf6324a1bbc377196217543b9437786a60a3c1dc8cc315e2312a19cc61b04010b261fc80230fea0ce469b883e84ab1dc400c801f19ca1d247658d2b0f1232c4812825504ca098c6a38c1918f6044c67c8cc319ee0acc29d882306ee0b2403247898ee233943a48ecb06a634ac1478f1518961e943ea8c190726330c0b7878919d91e963b8902519c90bb631682e905da18ac6fb408587e60064042835501051e2621e84350fad0d4e1a9877399ca1dc61e083d319b51d761ef8cf68eb70f04235474987821d223a6c1631d2d1d2e1e283c315962b3433647498bba336a1a9c3c119b60d4c2eec3db16790d4e1e183c106a61cf428f851908a21d2c3a4843d08762e7c5d885dd019a1864224815f0386207c42b8cc3066a20d23a5c3c307821cf428c84510a3e0d4c66d8b9319da33cc78f8449183210d442147499e3e01bc21e435386a61cf40e08019003e019a39ec3f308451cce6428c9286a70fe400c80230e66330c3a490110a3e1cf43a58101019e0d4c6be47498f8e1ccc66180230bba3d8c3a58c1907860f04228813f1a4234143a48fe48bbb00641e18023020217723a5c3f9078610f4220861920211d262188ced0e7b0fe41f98f008e671f1c0a18ced00460fe40958f8907e6404428f86510966186456686f68b2f122c2cb47318072054404041f983da))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc044843d103e02bc19a82f886cf006400f83c100ce1fb43f7856f1fe90d7623d846910a90d6616d82eb04a50ce639e8337866e0c641e283c1176e024c34383fb0032007c3f0875b00ce0ce41ac826b0b810d663f0868707860f043e4878903e21f641e484c519a90ce61e0862f0c521f643f183c90ade2b5a19bc7e7010a1af435c8329804a006400f802305c90c662e5808485cb0ddc6e042d987b23342088c17302210b562898366858b18ac16242b988021e6a144c03d1f59087e144821e854b183c15242b788560e22153c2a711490a6e19787568207040c77a423d80623792116c0311ff1082e1fb8e0e83e704d46d741e18a26236a0d0cbe91f6d05b609d8f9a828b0dec17f8341076d02261e1868c810b0954172816d025e0224042820b03e608f415b8247028a21cc32f8c11087a08b20a2c2e50112095411e855103c2091c0b6812f03e6082c1fc802307821a841b8882910ce0bd4199829b0fe606840598bef181a0ae43a0873b0e121d641cf812702fa05145d982c98e662ffa14dc089047a151c7ac423d847a0224307862902da04bc1fc83f300463bc416a8a390ded08f6044860f02da04bc17283fb07e615545b9867a8413305c5ff8c05181e12745d941f3841602240b6812f0032008c0f94085841602240b6812f0032008c04281f381ae08e40674085810a08f4104881d107e02240b6812f05ca09541e283c3056e177c1b28d870c2620cc24d81f2847b02240b6812f05ca0fe41f9860f0c96155c33d82d51de10826044816d025e0b941fc83f30032008c105823d047212e406b829b02da04bc00c820b0046022411e823901ae0fcc1fc84b91052212c05b8c11092e082442f423d847a05b409780890416006401180cf056e0b9414dc29b048d0ade1fc83f3078612e430984408537095432f816d066e082c097808505ca1f0c18c8369087e310c131839d1b0508f60b6812f0416006401180cf010a1fcc41481a101660ccc6038bef05b20d92105cd0d0113095404480850f7908261fc802302560d4c093408982da04bc17283f90046082411e816d025e021412a801900460f0404480d7019e18647b7820b094e0a6c15b829d8c56192c04986f6853720d42318836841705b409780190046035c30c83c3087502260428089103a082c21e856684170954042816d053a04bc14d88410d4620dc2538833016e082c1648c06853b04bc1fc8f888537192c315812f07f20fcc01186f70c320a6c259408984aa0f0c3528339053a022218cc16d025e0fe4011812b05b33d8c6c4408985ca15540b6812f07f20fcc00c802302560c6c1a68089087e3d8c7378814853b05b4097825507f20fcc25982d9053a301c1cb833306522fbc415881b0a2a362214ec12f07f2008c14e42d987f20fcc09784b30046082c14ec22d05373494093422d909a02dc415420b878a0f0c52582d8841305b4097808504aa0f1400c83c3004620f4104820b094e212414d882701ae0ccc05b8a4b149208b214dc16d025e0b941fc8023047b084c095422d8cda301a109c61b0ca20d2433e420b85ca15540b68749069a204a104c12f07f20fcc00c8023056e2174315864b01261bdc30c861b0966035c4248827092e07ce05b8c1082db0b9412a83f9078a009400c83c30f8e0d642a8816d045a082c0f98209095a12bc15b862b0c96024c33686f71b320a74101823d06b9082622f84a90ada1f8a0f9c20b045a05b40ef8551010a0b9412a83c50426152c30b829b104e21bc2d382f504a216dc2dd873f0f5e191439082090f7607cc40942098ae6082214dc2e504aa084c1e2854b0c2e1172109c20b045a05b42a883590f8e02141728255078a009400c83c10402080c10983190d56110c22f87af10ce0a6c2b585e1195a147c1ce8c4688871abc1e283c1042612b41af84d310b60a6c2b5845b197d0c66105816d004a006410182010aa20d643e382e504aa0fe418c84ad095e0d7c14d835d8af639e41394319878a0f040b68019041600941008213045a21ac4328531104e18340ef855110de094439f877f063214fa105c551041608b60b682e5004a00647a6900b03c30f1430885810a9505b61ac87c703c208b4789816d042108b60f0855104170d643e382e504aa1f8c35587e504aa12b41ae861b1b3e0ada0f0c55106b21f1c04282e504aa110c105822d048e11cc43788270cc2204c0ad8c6d03c2133c3dd4473845a095422ec5510d561f92116c2550aa2082c3e38359095a0adc31584af08860b941e283c3012619b422e86af104e11cc0f0822d1026133e14d827502ca15ea239c3f318da0e5c7328c2a88bb211442e847308ba1fac760884e88b70e5465642b7856e2184352885c856f1abc3538870845b1ffc3578804841715441ac87c705ca095410584ad0c1e08b415b86711b6a1ffc3538808856f18a41ac83c5078619b416a8d48845b082c30787c706b212b422185390aa20b9412a822d0bf229b433e835f101508b63078629078a0f0c33686f70ce219443a581e118da0c9c41786a71061082e22185390aa2095422d882905ea18347a688070f8a07842bc857d10da082c298853f0f161b7c39182b7072a08b222dc45b04aa0b94123866108860d643e387d103c2056c636445b8aa2095435683590f8e3d343ff87cf0952133c3fd845b0ff9110e2a883590f8e) (q (ReplayFast.packedGroup 6 0xc66203859919a6321c5c38aad1552329428281391e0e07546fa86f30de2377438e86dd0e5a3da4219825720ea303212ec40b029e101c32386bb1cf609745c78cef19d239ac20884f9090234e4375425d880e166436382270daa00cc73586f30de21bb42fe8ddd0dba1cb43b582971f423b84673850502721dbc1f383e9191a1df424f81d50c120c6412e46d5880e1b1c1138b8b171a3b8c3b68ddd0b8a3e845c946c7995632a45bf841109f204e436a46bb8bf20f7c2e18cd68817053c2038b150c8e413473d840b0322027413b8c47186237d45b4440b962a310c5b48c451efe39aa0a7c6bb0db6053c36386bb1cf61bdc7478ca719c231c45e68cdd044e3a3c653840b14ca111465c8cdf02760e4c0bb84ef035a1c5c6ee82968def1b1c35d8e7b19c21b1c63886c7171233740a780331cae1bcc6ee85c9194e089c37acfa10b8a3392065c6f10e5a1c543758763027205dc20c80cb1f19053e363814f18811b1e35d86710d761b6c36386bb1cf6053c36483df19d2141473d8e8f195a102c532844519de32fc36fc177027627d470e870e8db30b7c6a246c78d761b6c36386710d751b2e01c85968d8f1aec73d86950d761b1c73d86cb07be04e4282841318ee1b560198f7c89831234260838716a91b3e1ef8cee8d97185435d46c99cf61b0a363c6bb1cf6053c361c3df188d1afe2fc8cd08d77170c34146b987263e7235bc27d02ee3cca065cdef0195053e6c8814e8aaf0f7c65f414f8aae2f342ab814f1cf631c45c48ce10b92329c26bc22709ae32222abc14f0db6053c2ab86719cf61a722abc671029e39ec34a83df18ee155c2e28cf68d3b0f7c5e9469587be33a2346c2b707a119c60a786159cf6110e1ef8b8e829f17e4668814f0bf22e1c6378e6b0dda1dac221861519a9053e2fc814f19a111866868460829f17e43388b870b32053c5e58c6f155e334c2ab8e6b19b61bc4396868d025e04fc0a18c0d196e00e408080a70f0a3a1c4a4817b1e6d1a367238cd5141e308c7b38c0c8ce317e466885f90ce22f2c6378cd30aae171466d46838bf219f666883df19ad19ee1ef8c768ce30f7c5cd40fb80820b040af80fb129d0cfe1ca833e8cdb117c126466780da30dc0278e870499194e1348f788ca30fec6c7464d807604043ce81490f0a05fc513464b806600c45fe46498e2a31e2203c40708b7121c22d464587a6329a27dc4fb036118e6681807a85f705f417d461d9e0e310230bc2491b85184605381491a2117d60c485f48c1b13b45d445f98b86169a2f9c031026233ec6b145e382e6132620a844909d213222a9c5531dd1169e1e9905e852b0e7414a8dcd0359166e09c8e988b2f029c013458f8d6e39ba2c3ccb90966317c61940d58082029c06a458580360492271c5fb163d0b1616284e28b0305cc37c8e28854308ec150425f84be35e22bec2c102be27322bcc5fb17fd11960af8465058204047ef4575828604fc65e8e4f180d15ce0548f8319fe3f222b7c14d063e04a22b6c0151d6d15ae0ea858d0db2097418a8d4088cf119c0cc413d856604f4001453d9b762a8c33286b3028227e2219c1d50066095c617864907de163c3be849f0c1210cc2f187610f6a1dfc333853d2181159e0c5809c8abf050c5a345578066140c2f745538dfe09f456c455182963172275c48109d62f8c771454b870e04a22a3c435112d14fe0b782588a632c6c29d8b3a8a3f177c67644d384d237c2267c52f077212cc48144c589762de225cc3930abd12ce24b8cb1072e328a257c4af07ea389a257c151014e34dc45044ad84c6055c23a41e7801a079a254c4810ece40aa250c1510937029c70583f2886f04ec21b42bd9d5e0bc408282bc892f0e4c78e433f8566198c19f4473806e31aa0fcc31b1ea1006600c81f888e3006431c44698032165a1eec01907b9059e00c816688cf0064629421980320862103c019040d0ad600c82b488c70064717445f80322b8a22ec01916a1116e00c8d5288a3006472d4445803234ea153c019054d110e00c868287ff00646f343fb803219321fcc0191cd9085600c821487e700646e943ed8032352a1e4c0191a390f1600c8dce8787006422243c180320ffa0f4c01903d1009e00c8026873f16347df87251a4d0e2626c82d886cf332c63141e58b1a0d9a007c00f07da166c0f24377866a12821b8c5cf08d50dbe00c8e1f0816354c08c825886db120427584a086cf3ecc860435d8eee2c1c001433984c6267219bc0f717dd0ca62418e608483050c12042fb82923d42165c6211b3903ae0b58e5f090e02fa070cee507ce3a6a05fc019014e00f46ec81271c16066426a80e101d6346c16580ce817b1a84352892a800702fc00180bc85cb111c71142db9ea22fac248845885b3006437a86530d310a763238ca484ab0f7c16c408988920124380408585b62e62012c2dd05d20eda011c60305f60dbc3194019810a006436480888033006412a80890d860ca200cc019004a1f5401187dc804b0224307802485330d7c6d040258fba00643ea80890d4e0a743f340238d5e1f8a00fc6cb0531006604480250032007c01180850d9a1b1c17240898112006400f8069010a17443b9431986da3d2a044c7e506320f141e08bb70786021419b83390a3a145c22880850d9e0d741b387e3010a1b54042869b08ce11c441a88531086) (ReplayFast.packedGroup 6 0xc8666185e506410f8e0a785c5079217240a7805b0b8a0ef40e881c707d208dc1f18f8101b2223c0958353017a1aec66143e9829e172402d85c5077a07440e381fd07c716b42e28dab099a14921dec3b9046605c444a888d113a12cc1de83c911420cd44498237113e1aac2bb8c66879316ac2d4865103f90ef66518b11045630f21d9c127025205142b6439b87da14921c6c01b0e860f321b7c2df0bf90dae65c8cbd09d632ea08ec5910b5a006408e8ebe86cf024c0ec859103fa188c2d68d0b1d7d0b1e28184f719cd0afe67283e319ed0296843868f1e91016e0a7809300b6029416382bf1b8a181c16f83cb0ab6053c0ec836702fe07321b3c1bb06dd0afe02d8149057d0d8647e892b0656241a05ecf6d017a239448342bf8b92171402d814f014a0afc1b08e4f07d10d860e48fb103a1037646080dd117d0c864d889af0d56267a174c0510b6e136c1e842db871a0b62118c55719710806225848907a216dc27240e785be36a2052c0a500a22d3c02d40c98916196a062c5b701920f42052c05b0292016c2e280a5018903361d988a0818b393c16d8f70814b016c2e2814f0082172405283d5071a0e141bf818903fa08042d58021201a08740678cb903760ef438740a5829e039c2c885c90186016c0498041014e2f943d9405b829e010402d8051014a08c4062814f0126016c02880c7014a0b1c0ec836f00a2031c163838506c103160a7805b00a20294020823100b602940a780930b92164406240c78c5e3e3a062c2bf0082029c5f280c305e2289c75740a580b601442e485c50772024c0a7804103b2164406180a505ce0b5c062852f0c7e033405380c703d20ba41c3811f1d7e13842d48ddb08a21a3466142e98a5e33347bb8491091e3e04229865512a1031e0288093008207640fe80650b5a16ac0638dab01ab188c68540cd8a5e0ee40538f5106de386406780d7070e18646ed854f08a2133c25f8c64818b02942e485c50772053c2c8838d070a031408c81931d7e14ac2d685a903fa08746b684511985031605285910b92053c02080c30b8a024c0ec8385071a0ee405383610326035c309852b1bb642541e440a58b2217240a780410186016c0288093014a029c3658be5098e031c06280cd03d209ec36a8d650c3212c47c08ccc819b010480740c58126053c02d85910b92010406180a5014e2f9408c8ebf0b5a07f411f85fc81873e54176405b8126053c2e481d90b22035416382bf0186015c02d82530c820bb42d6840a8187171406a814f058e024c0ec80c505d20d9c1b780c3019a401400c83210bfe37242604367818a0ba42e280d5029e0b1c04981d9070a0d840618193003213021b0c0a71a1604aa062c5c501aa053c15f85c9012601040ec859106c21e0c176839b018603145f2801905e2325c26043618b8a36340a782bf0b92024c020836101862f947b983cc86c3053c15f80ef0b8a024c0ec859105da0d8415f82c7077201040538d0b17ca006469b812b05e20e1c0c6852b08a2223c1b5836718b218321b5c52b119d0d860498cb919860d8415f82c7077201040538d0b17ca04ac1788387031a14ac2c940ef812639d457f85b91ee903562e485c50772053c07783d506d6006c73f805b0b5a35dc6e38dab01aa273429784450922047c16c8ddb0e420f262c98cc286d703bc0a785c50b220dac05381e90792130629586f688a340647b643c98a5e13041f6439b9ea212c42f3836f814e1bd21b5c5c901de0d641ea814f008217141dc85911d42066405383ed17ca07a42d48d77079214bc08b821d0e12330c1b088ce81df053c02085c90b8a0ee405781df0b2207f41008db90b5a16ac01081d71b560dbc1b580ef023e0fb410e852b1876328c661890311f223b448f839b05461ce47a140ef85ae0b9c077814e86df36ac2e485c5012616441b782ed029e17241dc8451023e1c5a228c451043a1afc65c436f81320dbc73a47219bb61954390423181860314118806a8e431c844dd89c68e431c8419a832f13791c864da832b136d1c5e10e85f98bf232e2387ccbd198613dc2c9421d91d20874195833511cd1c262c388ca846307ac01340a58e1208c411f903d13fe014402080a48e1301047e882010042075c0678fc31ad503be02082530402008484940a5814a113407e80e701dd1c0615b83cc8d7f010435f8fc3210d1bde6ed88ce8c1b2e843068ba28deb342c09346d59f2603ba363c44f079917e62fc8b288d7f0bc46b4844d07991aee6148b6502822eb21f1c3e316791a364ca89b1066a267a263cec91dda131a304c0a700823c4406b45fd9ee635a41e643679f0e0d9a2fcc3e3197d127e33a85fe85d70bac22982808867075413e87a0829f170c0a7440b9a1636aa193c8c711920c9c465436f8b721a320a7c36f029e2ccc1b7908282db198c0b6839702e641ec19e43e98b8a14921b7c3df07c2053c2e18b3884bb0914843414f829e0dbc203843308160fa473d825d029e191c66e8ca718e2338409c8033044e01fc3798ddd0de910ce12e8b888817053c12e8b1518810fa635f825d84ba0fa473d867a87d317e4637825d829e0dbc12e431987be32b212ec40b029e101c32385f90b3209740c8809d04ee0c6473d83df171e33a45608ac5195a323c73585050272075437986f11bba1c7436e872d1ed210cc12b90751829))) (q (ReplayFast.packedGroup 6 0x24d20e7c4810b35072e26a8f60839310642fd41c799de14ec63a416799be059c36741b98bf632320dbc2271a5106ce0f39052831300dc3aa416799be049609283d31cf633520a7c393055a1e6439a8f40827b16346bf827d1fae37ca094c1010af904961f08b368247347c09e41219cd635542af411b88de046a08fc14d025104763228ca4822b0c8c1e0410f8ee2336a00cc5c3003104367ca8ff681df426c2b940238d56008a00fc357003d039e01d822e81bf00645ca40d58d36177a064c58d0c4d03160c38cfc80331a0c2e186db0031007602b801c8033053c0ec801904d2029401d8051018e037c2e28f97018a045429780e701aa032411d83bb07020dfc08f820d0402127a064c2690b2207f426980d91b460d0421e8f81019210bc76e40e7829e1714297803b04d23e5c02880c703b2039c34b811f01de17fc22584dc81df09a4161867506c60e1410640e7829e171429780e7047e03ba073c14f007609a47cb805103b2194c0fe84d3058601940868f61089e0b1407340c5829e029401d801904d2037c7cb85c500a2031c0ec8465022a10f4062810f023a03bc34b8189023e17fc2259030823f1644335831d019103be01d82691f2e07fc02880c701dd047616186750c45046e4d3894281bf02942d28115029e014406385910a8a037c75f41198bee35944cc411580321714292814f04d2171437b410f847e0aec1d58107062503be36382f081cf113c26f40df89121b4206ac3070ca503166c68d6d03f9030e0e590190b261abc4964019829e35c400c405b87be323a00cc14f03b200642a480a50076169402880c71842102a02cc8d5118e0cbc4644021802a3ef200ec09911b203ba00cc01d00a2031c0a7803b0b8a016c2e48599004208dc061840f059a17ac3108019018a05c40cd805903d6009c23882a70236045406a80df037e36c4106899881bf02f46618361119623541d188c881ab16dc34b8fe2818b03140f580510186103c7c08237018e0a9c06a811f028a0dfc09440d585d2152a062c0510186103c7c081ff0076019406c86811ec2049a00cc14f00a2030c01d85910b5a07bc0f680191b56019410380df024204741f68f710219008602d801d029e17142e48591018a07f46b680d502e210f401085a907da149437b4021829e00ec101802100a2188c08780e7037e019a073c0bd01cd043e0498051018e07641748387200903560a7803b040600840fe823f01aa16a40878119076e0d141bf81248233046422285251bb6164a06ac14f0076080c01081ff03fa3e040a7823f01aa1a041dc40d5829e047c2db8df8818b171400e805b0b5a36ac2d5809300a2031c0a781d9018a35b421e80d4823f02f40b3410f80a216dc1e183d0818b16ac0a7801d0076014406385c500b6019421e8ba706cd030e01d823f0606019202cc14f1e1a00762e280590b9216a41fd8d8f1b5616ac32e801d1ade1644061812f023e0fb4193836a8187016c2e285c9003a35bc02c85ab0b520fec6c7811907aa36ac0a78e7f018a19fc2f58d6d0b220fb4061810f038e35dc0f88280821f08cc29582fd1129030e09183271972149438740598b92171400e8d6d1ade053c2c880590186047c1c3811b1d7e02f42d680e7060207d4087825281cf330c465900711a9030e02d805902e217242e2801d1ada0f546b78359029e0e9c2c880c303663e040db812d002a00840738202836f04bc0db8115030206e410e830103d607d46b480268373330c2f2859d06d506ce2c885ad03de0fb410e82d9017a330a02cc5c90b8a00746b68d6f00b6053c1d38167017a0e1c02c416799861aec08c8895114207bc19a889280b335b41ea8d6f029e016409486c107ea3e0416c81ef017a0874661411999861aec447405987aa053c2c880c300b23e0409580150042080c180836e80b30f546b785ad03de36ac10e81210712330c0b38dc7017900762e4805b0b8a053c1de8059079204641f581b909861c34173837b003a15b40924119829e016c2e28059174e17241de8119036607247c080d9025a0e1c05e82be8393016c08c85ad1b56047c2e4814f00b217141de81c10bf20d8415f81bb0d5e1aa448441bb91f2240c195891e823301640a785c900b617141de81191f0207f406c8237111e049c09581bb03020e1c22886bb064104662d6814f0b92016c2e283bd0b220fb47b885ad1b5616442e4814f0186016402d85c5077a0e9c0bf812302420e2408c83031ad2006208cc14f0b92016c2e283bd00b206ec5d3839a80b3016c0a7811900b216ac726405982320e3c0a785c900b617141de8591039206d46d881cf0b5a01646d583ed046e047c2fc83af057e0b1c670860d194e14845a584ed1691073e7c081fd01b2051409640598b92053c02d85c5023207246d885910b5a36ac1f6811f091e0a7c0e7811d059601644cc41cf8b8a073a0e4c119029e172402d85c5077a0f3c0e483b3091a14921e7c14f0b92016c2e283bd06fe06f41db82ff061607f46dc85ad1b56048c062839b8302073e0e78ddb075d073e66185e5018104660a785c900b617141f183c90232073c7c081fd01b219040968237070e02f465883cf0b72232c45782911189073e0a785c900b617141de83e30232073c2c885ad073504660a785c500b60f242c881191d7e16b40fe8641046e0afc05e85b7079d) (q (ReplayFast.packedGroup 6 0xd6434a819501b20dfc1ef84ad197d0dfe27e83250cca0f7c6238c77027612bc16a8c14832b036401b8efb0d2a044c0ca8cbf18da13f429d891b0a361554661865f124d065606c864707be2f4c20984fd1dfe036401b8efb1b760dfc727819486ff2a8c27e836d886a41ba0cacc15180e06545fd42bf82a60afa100d07f02b606441008fa886b30b1418dcef901b10b1616280d885ab10d415980f506b10976080861081b30f843db83e10636036412e8b0508260b542718afa85ab0f8416a8b3709e20eba16ac3b1077a10241f0825d160a27bc4f8831b0b3203641b682d5163e0dfc59e43bd87c22c4c12e8b0501b20c6c58f850b09390ece58d8f2f16510ec61f08b3509fa0ebe1f0831b01b20974582849d163d0e8e30f820a86f32af409d8378873f33542e5854d19b5010e0218b2686370f8418d8b3a871316f41e043878aba30944e8845286ff142424e410382b2121c56e40138132004c081437b97ce069a173c48702aa126a05fc03d02a2389c04083f5017d05962048165146a150c28a84831c020f741b681e081b30364173436d88120fe42ca81650a86145451a820b07ba112c194435d862a378a100c3151c65048e70380f3024503167b180c4824f1d0c229848f024d06563328b44830f03e410041158962196408a40c5830e026400d8195091a1c1482483870bee03121acc13506ba41b21a8c48d09410d16332814106da0cfe3bd8dd105590cbe1fa8dd881b3173c84340ad9c321b04056802101b20c7c844432b83221e8a193c057178d0c7603e86f10e2a406c0d4431b8836006215fc2c10c1108ce21e81511e2108361bd837f1eed0736113853b0b41060e113853b006a30bc38c8e4282bb01c41f781ec823b199437986f11ba21cb44fc86b280b700ec13d8064809b016c73d804d0239025e33086631969016e0268319194d013602d804d1ffa016c02681830466016c026818320c1013602d804d00de025c0ae83d30a6e07345c3415d979a01340378b89012e006473d832b048d025e04b815d009a01bc221415d812e006412383590d39025e5e68019048e01340378b89073632242fd84190745016e026806f02ba016c5b88b1500de2de41938b5304fa0e7c0c2405b962a057404b80191cf6091c02d858d063a2f4c6968bbe812f057473d809683d31b742f8415d809a01bc8288b1502ba0f4c0e6cc871796104c2fd81858032091a0aecbcd19a2322463880330c71025e5e6838919c1013604b8779012e013401b831b009a0e6c04b815d0126052c0f4415d812e013401b822c809b025c6c8804d048e0f4c66984fd045d04f61e98cd2812f01340498097027a2e2c1e98cd3030639d40c28c7304ee37d4674413d812e04f473a87830032012c20685b90b6a0f4415b8ebe827b025c68c804d17d2413c1e98cd5181a10441a84097809a0b1402683d3012e19c45e540978032091c02683d30826025c73d82be812f00641238359009b04f43bc813d1b2204f466e8bcd19c605740268c0f039a025c2b08c711912163413e8c2f1aae1e3c60f85cb19c9025e66e8ce31972199429e86f9041a31c429b8cd1011a32241df80490b1a0ab413e832f012e1e3c24081731aae052c66f8e670d8108360a086650566083435983ef0946172c3bd8ce50ea60cfa106c7930f2a2c1c39680031d1612940788cdf09ce3852026cce3156e00dc049810100ce010c028804f009a334420b820d0ac20c846388c891db616340ea827d02e6313a0aecce3027a33841a2856118e232240ae82270a76303c01a871e868b0e6c66e8ce3027a32e41068c0f0282322415687950e5a3a2c1d1431b80a215fc3d8425985021d0c5f241e980a2031c01b82df079a019c0348c99006e096404083f503d21a4c3a1422d80a21b620aec0371aea04040ae83f501020d14137413d863633745c4813d00322fa4607822d19c504f600c8bcd1712337418d8ce30cbe04f2116c1cd04590e6e00c85e0863733942e58b8919ba0e6c68c831b19bd0e9e1138e48873733845c48cdd19ca0e6c3268c0f141e0e8e7238cde87372f345c4838989ae31c21c2c45500f90dae0198e6b1c0a3a221b3c53706310d861e98e7b19490d6620985fb00b508260188208845b04fc32f8bd9045a1bc41f79012868b40d41a38dd8866b13fc11683ef1d390cbe715878f1afd0cae66887331911038621a84fd01c10c9e73d8b8e86470f7c60a432187560e94178431d882617ea0a6c3b10299073621a8c0e829b06040a681cc827b04f4644418580963e540c2417f82fe05ec6d4431b97d2283c60743138626262465d4313828640ba17ece3700f90ba65078c0485c70b8c65382e787c22c8a171cca705c30f4c65282cd87be39ec65642cb890213a40f642c78bf630b2162c3d30c2a2e1a161cf95155d0a4e0ad848705250afe5e585fb190d0a9e0538ff301dd09a61348e24853f010c03542939c4a382c7b58faa84d3121c02081551c16119a02ec2e305c201741ff423787a633641ef8e7b19e908ce1e9867c845f2f2c24e8c86843b00dc133815701010836080815d0b7e11d2095c42b085a04aa0c1c1830f05081e2fd8c8a84072c3c07a8b16840303dc5fb41ff9c06115a0fac4b90062407a0f8c743084a035a0f7c27d052507b60a18eeb0481047e0bf831b023d07ae0bb8f9e83cf011434541d98266) (ReplayFast.packedGroup 6 0x297432f83f18ba60b0a1b0cf0b051239ec16280d9077e105c0538361021a055471283f10b010d8606c858d082e04e41b0841f05fa1bcc0b381731ba2123481382ad06b10a2605285cf05c508ce053815104663f0c304828905e22cb40eb845c88cb2cd459b8001886a04d407a8d51000203d46d3445582ee3d72228c13100f205dc32486f0888b03e42808bdc88570434085842a88871434280831a885f017c1bc442d9e6210f4440442b887a41ac14b4425891a195c7bb441f877e01cc254433f867e0db220ec4351d69106e59c83d91661104e66a83d919dd08a629d802f04523eea208c3e5191d039e2b080e70099031619380c48407264c3854187830e080a207c2d1088905b62e3801880eb04ec0b6401180ea0042205c4910add0fee15681410f1e1e4c6ab8b0721150fbe6778cd7141e2d5c60a43ed880624a21f5cb23001f0f946564007800e003a1f4c3db190d0f8e1f28b8e87c30f0c65643df809a0c621eac05f01490f4e5a78051079f169c33e43cd87b631ba1e4c04d03290b46201801883b305641ac81d908120b4430d86211f71097607c80f504b90f0e1ec8ca4877b0f9458243b198ee0f9458d43af8a3a19da042c085139d0e7e3658e251bc6075c781437f807e2bf215cc51105720f7425b4379a0d230fa1b5c3db170d005e00b864a86cf005c2c34361802e18721acc01719710d1600b8ba88647005c689431b802e345218cc01716650b8600b8ab0859b005c55a42c5802e3342161c01719c90ad600b8ce0853b005c5e64297802e303a14ac0171565097e00b8ab684bb005c5854243802e326a11bc017193908be00b8b24845b005c638421f87ca2c4a104cb8f07ca2bea0cac017188104f600b8b88824b10145d2410d802e3372070c3e5188d036600b8c8880df005c0378b32802f106c00c8016816b054c12f408d806e3bea00bc017046e036200bc0d9032a005c0928209011a038473d80d9048608b401d83d30586012c20d828f009a02d410f810d181a04f4376876b1dc233540cb806b0d1235aa09ec0d900760f4c09e410d87a600c403c839f0de61bc46ee8715045d038600b8195024a082404680d900960f4c161822d20ba038420d828f009a02d408686ed0ed63b841ef8c1519de3af416f8689032e400a086c017032a049410480d900960f4c161808d045a417420d828f009a02d403b87a91e0e01f4097825d052a3eac36580fd020a075c6fd810c852b106c06c804d016a00ec65d827317c238943028259134509760708322827b1ea47838cb7054e04f2046c0d9011a39ec0468195024a0824116825d002e06541e982c301b2012c20d828f009a02d428583df18ee3054735858306d600e437984110cba377467781971d7a3cac16f844f05e204140358221061e0c1c6b0829704ee0e743cf8cf709a2158a12ec017024a065410480e1845a01e4376876b1dc201e437887150de6377409880d90096142c0708f5707be0a540b9875d19d238c4677408d802e06540928209045a0f4c20d8c6f1cd6142c37986f10b06377438a8411011a33541178eef181908be28580d900960f4c09880f501c22f2414a813d02e61e32116c0d908360a3c02686c9209908261e982091795065609280d907a6065410486470599082633880d8832b036414e8bca824b005c0928413032a1dbc104850b082617ec20f90430ed20004699809102e638946454209802e04940ca850b002e049414784130116106c1049042832b0364147841b009a104c163412581b206540928367032a04945ba80d8832b03641708125032a39ec06c4195832a142c00b867b006617ba0cac12501b2014473d86c301b22d3c00b904b0bda0f7c2e98cf6824b0f4c65285cf20b9005e06c80171cf60c6c12e822d0249062620482c4824b065415a825d002e049420d80d9009a06241e9822f06323b843b58d4d1cf62f2c6438d070b1a40e20c4c0d9209a06245dc431b824a0ad412e8bc306c2036218cc0d9177e0624637422f81b22f440c48cd4824b049404582b5002e0f4c18c84f901b239ec1178ca48633036415a841b009a005c73d904c812f328c04b8cb0858b121c2ac4125832a049400b42b58b9e005a12ec37f002d08c621e89d2845b106c06c828f009a41341e9831b027a08b465b826702ae263200bc195002e110c20d80d9051e013405a83d304620b0c239423188360364147804d063624641184017832a417422183190636036412e80170836149c06c89190fb6191c15a8113123618044e48ead038e120420f876b0ed22a8c20e8d331ac63b64000800909760f7c0f98c011f9a32fa12ec0d9063600dc0288efb046a039c06c80371df60f7c6778cbf19d2323c1a2825d18290ad6208841317a1039e62e826101cd08b62828378832b08b40ca83590836036402680b5058a0ad41e982c31f460dfa1b0c1890e8d0ad606c84fd06c239ec15a437f81b239ec827436186c20362162c0d907a639ec66942b587a608ba116c0d9045a00ec20d83d3056a1d5433e42b586b2065418c869509fa08c2116c195045a110a118c3df090908b606c803708360f4c116867c83f73a1c336401784c2317411d803703f6039c03680171f9a0ad20d9c0f503650656162819501b208c429b837f095a1eaa118c0d908360dfc256823086ff036462e8261064a039a0cac5cf058a)))) (q (q (ReplayFast.packedGroup 6 0x1e4085843d0092036c232840501ea02146738501026a10d40ae893702ae32f2042c02d008a03d40008f531c121bec09986e51976018c78d822518e501e600a801100f203d421e80db1d96173464a8085110210d471e4085887a03940cc8ce7086a055c042419981ea00040e58cd281b7022c0b3810d02ee06c203cc015002201260248ce7171a140474e83e70371012600084511715005612380150b9a03d4024801501b6042c03c80110332040e20083f9021609f42da887a80f30044200808b02b2121c1e0858b020601e40cf83e9163d067e13e819f0266084412a8cd5197a07dc11d4255808a05dc20c83db189e32dc0ea823b9e5e0f32108cb31165207dc7978b1a833f03d40cf8e0907b633520cfcb371f322cc2081c401090e0f040ac81030333104458f41038b1603d413e81030266066459c8cef197e01140bb84191e5e313c0ea8c768333060c1f283b2820716d449940db802a1004024810b01ea004406d85110b9a17441fc88850b6a143443d827d19420f9459040db80920044147808b021603d443c827302b621d40988afb06d601e410440159e16036c0248011063203640ac8973020600540b98e53062a1e1a06dc199033e0042024c2471df2036c2e880110092173410880f520ae04c46df86f10e2a3b542b88cda8423100400bc01707f1012606d82110ba2004411d804901ea095412e8b8c84ab05dc6b185f30dfa2e4c38a8ff0842337e42008487024f16c475f40db80220a4c20480db07f2005c09383ce81b7004414980370422095415a85cb0a5a036a108ce7b04210a4e0cf81988397022c0bb8449114e072c441425d8e66323211dcb8708a23352093ce7b024e0b1406c82c304fa1252108c167056a10640bb80d904fa1adc7208393044e0d64797822c833f03d409e81311b7e1bc438a8ed50586144c1948e310d2205cc0d3838f07260d6433986d7033e3e920ccc16708a204f20c4c28f0a220fe42e88f15092e16d448188dd0a1a1ee2042c28f197a0e4c042890082bb0e4c3ba41278a26078469140db82b23cb40c48d230c32372c4d08440816b042c44040178b6237e2008c011002e173417140b18a22380200bc011002e0faa03cc387184a3c240959029024d005e0088079002e02c4765816b192a17341f040b180220b8a00bc011002d023e200848702aa029c7128de31c160fcc0cc831f1ed60bbc06d80b501a637fc28e82128047165c1538534802301e40ae872f00f2057477c85d500f20574085829706323c2c06c8045005a097420481590fa608b40ec81d5064a0ce4131801512621fa43428e5302e60c540088e8301621b7449e86ff04220d241a0808f128a251c49f83e50045061e14981b2828f1444200814682eb14ec804407980f232a403c82e300f2061c0ba823b04c301d4381423b8b9a32b46578d2b1d9610142e88cb11e2a197c11d816908c615542598c69022614ec4e5423b992a0f0a0bac07902e9061e03c8017802e2dfa03cc0790baa043203cc24700f2022c2ea815d030e059c0bb80bf0363149c2808297087a03d421a894b039625da0c3c1871f9a0d642e781b104c21cc20d8c2b5045a14ec06c86650b3e0c542468dd8830f0a5c28080d9095a0cfc1ac415d802e175409e407980f205742ea832282bb01e4785807902ba409408581870859057603c8017172101e62ea8017027a0c6407c842b021a3f341ac813b0cca12ba00bc01700f232ba0a3c469016b121c06d8d3e80eb17442944017802e01d405a8147090e175460280f50262114465584010ba20f146588f270a1a05cc04841478baa32a205ac01700ea05740ef81470169057609c8493002e01d48258e570de21cb403c8e691c2608ea076c3e50b9a33a205ac5d5180902466ca807c80eb005c0d8815d0baa2a4405a85d5152200e404980a70a0204e41288ca303da3c1c1f3847f09021bcc37586f119561d4c699871500ea32c428b869118aa13840768173032606a4048827b01e20a7a128c4931f060afc218847f0b35057600b81b10baa31a473586f30dba057465484011bc6121c1e083151906162c77e415d98d2140409c815d195a14ec52e865f04771744658415d8a0239ac37587631a6639ec65284551c5232ac0b9848d204e057465141b388020b9a05ac0b5195106c600b807902eb2c8c1f285cd195902d6200848705ce03bc2ca83c080f3175400bcf0b016a0a2400b81df05c60a5c0a3810d026201e437887151f22059c03c86f10e2a04c407a823b02ea05cc0d4850d07e105d606c858d1c620b0c5a6823d0a7240841ac41478272140407a8079086a051c37887150e5a06c40d4836d1c26129417a825102ea362a00bc0b5052e04c403c86f10e2a3e440b386ef160e1bcc36e871d045a005c144848d0536043416a8113056a14ec0d9835902b6227216ace7b058a0efc02482fd02e615ac06c429b826201e437887150e5a1bbc58386f30dba03d4280843505aa07cc0d881a91c261294001800d01b20bd40ba83a105363a0a05acf0b05120d8420b82e301b208ec12f80390126029c05a8359026e01f437986dd083e04340aa8de3090e3f0c7058315165a3a0c0e98596883f03642c68070882f0d84144822d1cd61bcc37586dd1a66105c08680391bc6389418a81731c520b14028859703a63a0c06c4417856a14ec17185010272) (q (ReplayFast.packedGroup 6 0x6cc0004095826e01f46c986b880bb017404a8b3b011f0124202808f0001025602e80951675022604480151739025604a80751982004405f8ceb0276032c5ce80151a11032e0448079175d02fe02480010116061a04ac075010733040088e231b6e020c67585010dbe33c202ec001011602fc02e408f9d9605ac058405d80ea004404a805d011e3c1c0658b36811f2c0c0f58af880bb004404a800100820124067808b163e01740478b010e662d02067c011012a00040208075163e0a3c045827d04e6231412c8dad051a228c75c837d10f20674465409580ea004404a80cf01be3c1c0658c8c81bf2df40f58b76819f022c06f812f019e04446db8e2301ca2e2c17e8ad081cb033c1558001011609a206fc08b1c6a033e04a80831915025603a8011019e02540a78cbc812b09f40bb84190902025460d86f881af0a3c1c986650276256c4af8b6d12b9033e03a8011009200040d98b8b0bf61064673408380920004045808e80b3011402c407580ea00040248081880a2b4a03ac0110102000404180750272140414780a702a638644478173063a09c203ac083010204e42808493009200040a980751135020e04180490b9a082205acafb171a079c5bc4083810202d40418001009200442e681530272124c14780cf091a0afc068c271111d033e05381531d0e00e41478251022619b40678cd9011233c2067c13900fa032c6778c75038e089c4ab40b58092173482b80838102124c000808b00cb0b7c1e58e23014e054c71a8e8700ca020c17881931c3102c603a842281030124058808101d902c6058808119d502c604080490002004404580a702a638d474380b1091a386470580b50b9a036c82b40b59bf218b41b740b19716339c20c8206810700e46fc8e230c5a1594226845305e2123c7054081809200040458073890e426c04780b1028d016611286e1164d012602c8011051e012403983590726172c2218aa480e7000405380590ad2022c02480af064a054c039803d017e39740408109069a0d1c1a185cb0f7e033c221852f047223b407282f9123901ce000815300b201240868501027a04e444d85cb0a5d016602c80a480cb00e407e8eaf1a363e4a02cc00100920044045807300b2054471a8e5d031a12347058dd9014e0a3c23a80650b96110c2978e01049222e404184971511020e01c8e870686086405a406582a200e404183f708ea382c05382ed0466370c0fd826e80b301cc00080a700920044147805901a2110c2978065073a240c10683b90a0e0eea068c0590b960f3a02cc40d051e043428080d100b2054c29783590aaa0ee42128117037501662068469051e03440a9835904e60e4c46788cb041a1b3422c83b505fe0162068c051018e427c24680a71c32382c24d818d1d0e0afc1788271050213444674073800201cc042c08b017d01ce02485270002029c008828f011601cc22180d71cf6043c1ce890307721c9c0a98e8706ea07e41dd40738092103400885cb02ce0f3c028852709ea05dc45480730e020f02039c7db083205dc039858b0b6216d41e888df088e09f468782428093000471281730022012404282c31d860e7463e80d8810b172c052406599f2336c1a28733046d012603280490022022c000803902aa029c7128e35031a037c273850d010a034406781e117061182042ce2502aa120c70580a7010a043a06fcde31c4a029c0aa8039051e037c06880cf03c234340a28213021e039605e83530b5d037e712818d02aa120c70580a7010a035c12f861681af0a3c1cd4085820a120c01c851303c20ca47008e73096a035c7b98b2d0cde11740eb8d8480cb01240088001051e01440638039010a01942418155014e389470580cf08be06346d440b591be0a444814085820a03f402880c71cf6120c01c8155014e389470586cb213e0bc410a85650502076c06f844b07450126000808b007238947498330800301240008011182e021460885d1183212645ff4085800202d4024808500222ffc0728b0901f2040a072c4051d9634ac0b78188816b02140248001016a004205dc429084e268481183f2816b101460984f502ee02d4584804501f23d4c70486fb0dfa04bc3728715035e0e4c6038f1717f6089459340b58b9a325482a4085810a01240008011182e2d7405a8c110356174460c40b588022ffc13e8733181a173460a8d5f002e2c22042c0010022305c5ae8c13083215e2024c001052d00560658f068003012407a8435010a000400a843d02ba02d2024c049002a33aa000c0850092000400a801119d6140407a8435026a10f45c880311d3a2f641f386eb0dde1bc46998b070e2a02ec44884b9001233e477480e4810b3c2c024c049002a03d421e808502ba042c83580ed81da2cd20aec015087a00441478ecb1a56173464a85d11e2a38f421a890102ae125a072c48d0a2e1a444b384e113ae045c18b89be810b004400a8001009210fc07280850a0203d45bc81ab1d3a024464981730a2e1a447ec40858a02126404285d11725039607a8b8b1b7e1bc438a8ed50ba233b206dccd30e66322a042ce9d07ce17ea024c001002a03d4008828f011610f40868501026a10d40ae83590092055c06c893704fa40fc4b08dad07061b02024c10d027a3a741f385fb01b1000600a804919d600046784079990a327a024c0150022) (ReplayFast.packedGroup 6 0x1c0a02cc05b008a00b400780590001016e0278045001e00b400081630e9a3b2c014805b0b9a0a3c58e860118e6005c645405b810600b2027c045005a003c00085d11e3e013c02c843d0aaa016c13780971cd226aa02dc5d5005901662ea8eb0809f10140008163010e098c0418ca8808b003c016837f000100b602280011c9e00b4027805b045a0a5c07b805901b1016e02f8288805b01140008e4f009e0224022800f00020a5402d810d00f20d6406c8297086a03dc016827d07f501e6000800f008a013c044829501160f540b18f1707ee0fd41338541051e0bb403c4089801e00042a882e2809f0004027828f07bd01e60c08ef7023e0814056405b9e5e0592027c001001e011403c8e4f009e022404981650b9e04341ac8665045a036414b82b500b60792044c08d063101e600080e706310146330866506350116044835900f201442e785cb008a059c17182c308320e542a980d88113014403c85cf008a023c0b382e301120362047c00f00f201442e780451e5e059c17180d9045a10641128f2481131a2c086407987aa0142038c2b500b714ec11640518002014402d87a50b9e0132037c16708920b1202dc3cf00a30004007805b0632052c0268ba5147a00dc02883f507ee031c11a8ef70506174c29283a905e2159414082eb0b823624095405b801e01bc000404f809a08ba024ce551d05003e123808900b6023c0278049000217442e6800f016217342e885191672032c59e400f800201c470386f31ba2003c00083e519d233dc64784830bf635fc3c8865d202a32fa038cb23166a10042418b1f04fa02d43798dd100f201c205ac07d019204bc6ab8a350f1e3faa058c3e519ee0cd405840799afe05842874071967a2c7c584858d1afe08f432e90151651016e123808f0002012402785cd0ba2146404480bf00b601e406b80b50de6374406d84ff0cbe35fc0388c8e81b7177465840b580022f6472780b481af335c66d80cb89fe197c038c6310195016e04985cd0ba214645ab80511c4610f406382df00e23ce42278c9900b609c408d40b585923012058ce4f182901e606d8ca8809f01242e680b51592023c05a808900923aa420980b100021d3c71e8001090213a402783d9141e07b460a8cbf02022d3c032815f0ccd013e27484810002035c0808039169e07b40368c37009e32dc09480790499035e5078c0c816b022402485cd0002020c05a8cf119ea33ac24084e907ca3a7459d8b57182d02d604185d5016a02c402283e519de33a406b8cac816b020c2ea83c700022d5c6fc80b50ba216e479c80df01ca03ac609833519e503ae20c8a0f0af103961748caa81bf17440458ced0c62168c47040d78d16323a058c0b11645033e7628d55048102d600083ef19d102c659b81c9163d022602480890092000405f80b10b9a14645c58209171e2d5c2e8843d1c222e4c79c8c80816302fc0248001171a02d42e68b91171613a41048b0d02262d5c5ae8e1101620b3c2918b92816b0b7c5c880bf1716023c5bf80b5171a13a450a8a1300022d5c711803b16ba1d0c62d8c9916f20cfc4a48b808197247c7a2891c817f020c02440b1815e10d4118408f8baa0122044c5cd20ad020e3a7800080e314646ad85f480cb0404020815f01f60b042be875f01a61b4c00d8a070c32016c1d28fc11db50126024813d00e23c2c03282e280f3057c7424065805601ec3798ddd1ba2017c06c873308660b1411680a51bbe15746a18f210a72088403240718092017c2e780a48093000402483de80cb16246dc85cb1a19012609e831900020124032856907a5012602480658b9e0ad2024c0011e160a5c024822d01b23c2c2c68d2c8093097c049803b01b2163407f82850ba60a84161823d06b1005e0ea8e430e32386a000c001011e000410f8001002e0194024807120b101d658c80f717f101c620280790161019602480010112000410f816d00022da403a8c31002e310c616808b1892020c2c685fb1c4634b40388419185630d4622803b089e01440328dd6812b10d45f74017802e0004047c195011317346234017802e00040249059043e0216765816b1929005e00b85cd0091005e0008c47002e000410f405d890e0f0200bc0170b8e012200bc0490802000403a805d010a005c041408580ba01d40008c311892311420c82c68107020c618407380e606ca041cc2d18921ccc61f40758baa012202ec00116d101260ca800182da000200ac1390121004620083ae80030044024807500020a3c2e883b8800300040248075002a0174202835080bb004403a80490ba2017203cc4050e0637e471184cb024d017624b828f0675005600a808500010056008807500ba32f41c98015009200040d98ce7088a2e3202ec015002203e403a84f502ee3d4c37c86fd0dda1c540d783931c0e2e0200ac015011e2cdc00a808f167600540478075000200440458b2903d603ac59a401580ba01d4024800100220a3c13a8079166e0a3c0458177114605e40d988cb07262be400a8b2e80f3004403a80951982020c0448baf1a1204dc03c408980ea01240008089036633aa041c07501060256008828f00ea09d405f8095197a0e4c5c6813700fa1bcc37887530e2a339c280866501ae07b4779833d08fe05cc840409589ea05dc0658015012a32ea065cb8b03d62e0205fc0750092))) (q (q (ReplayFast.packedGroup 6 0xc640ca8359011a006417182730726232c3128ecc8007065404680d903aa000c1718007052e00d4004813d026201fc0c286f30de206dc36e8715056a385c13b809d02e603d417181a7073a02fa004c007000a10f40ca8007052e002c06c800305c6002418c80f3044a061400c81d503be003c0388113049e042c49d400f852e03cc17181850b1a023400786e30dce353438a8e1704ee37b4100809f02ce172c0b98ff10585003e0468245008d00260c2858d011a341c13b8fbf0306355c15a878f018d001e001800b000a10c4004872f0f823c2c0b480d905c6077c046810d001e1dec011816709020f5c16180a70b960ad40388227074e001c3a2802f082a0c641628e870039003e3e08f0b0b1a07540468dd10e3a1b7460f8e17058609dc683831902ea00ca004c0d9001600140ca813d086202347778167039e04346f1831503d20022001c0d9001602343238319005e000c36e86f3001e0a5c7e6807b0279003e00186dd0de60234323831900160654007813d02621eb2004c1d5002d000e04681d500160014218819500060a5c7e68eef027a059c0e7802d0219000e0468647063200bc14781d5001600142188195059a0b84079800f027a04c403f86ef0de21b94583871517e2000c050800901460ac40318223004204340ad86851ca605cc18a81a701fe095a010c0af092610f2007c0b10329002e0028431032a02341ac800b05c6191c18c800f021a04ec01082b301e6000c583877700b233140b34021832a0d64007810d00160b8c14b8021027a00f413280d91e1607540478e830e561cb476c805902cd023e18a808e80430654007810d011a002c17186470632001421881cf02ce0a1c010400f811a002c171864706320d640028431032a003c09e8ed70de61b74091829701b20754016c35d002f3a0c0c2400f811a002c17186470632077c0ca872f052e03cc08581d88017002c14b8017001e1cbc086400f803206541ac849307260a3c785802d001e00ce2e582b4802f002c14b8359000a10c40ca808d027a00cc09b807f0de61bc43a9872d01720434662816720e60c5400b818481730d6409e8137006601fc3788715011a38947fd817312ca059a005c195000a10c407a835900160c64159813300062c1c389808d072634040d3400b856604cc01a822501e602e400181e30e0e002c3738062817303cc38d871d0e0e1ba48298009164d02c6746810d026a098c0ab888e80b3023419380588047398c0464021811a41fc02b8eaa800b001418c808d07b6423412280a4800b02c40468019027a191c785804d032a008c03e86f10e2a1bbc58386f30dba012c010810d000a02e414b810304ee385c06c40b9811a0064058813d0c8e0b8c785804d032a008c03e86ef160e0084086800503560b0c280804b01b201f437887150de61b746e88e1704ee027c0b985cb01221ae46a180f106b23eac0384005811a191c02681950096001400681d303e61b2c14b40218162023400c813d0c8e0b8c0268195004601f4378871504be0a5402580cb052e03d476a82c3020609dc0468019027a00c4785807d0dde2c1c37986dd04be0a5406c858d185e356412d822d001a074c18a80b9055e00ec02588d90c8e009c2388dfb04f60084139815b0ce60eb41b24103813e41fc0b98c7902cd000600083bc81ff000413f40fd80023ab207dc001146103de0008a2e81db00045e040eb80022efa073c00116a503960008bb281bf00045e240db80022f5a06bc001160903460008bd28197012c3238039014e05548478eaf073e0342011c0b1011a04f412f8647009a065414a804b025e04e40988137021a0a5c1ac8039014e3bbc7ff82d311b2008c52a8219096a3d7c29686bd0b81032627a81f4816b023432383c8816302c404686470032341c06c82771e1608b47df8d570f1e02d41ac826f198e1024156810c816b02c40468019045a3c2c06c8d0704ee3efc6ab878f0b1a191c171825f1c422bfc025803707fe02d414b8183056a031e063810d081214fa063c0191e1603642c68c1f017f172c16140b582d20af2058c21d015b0234056818f021902b60468647009a06541ac8d711e1603642c684ab012f37ac0b3408f865e389a046c0010539022e0008bb8811300045e8408380022f2a03cc00117a901ce0008bc280b700045e7403f807e25ca023c05f052e0b8c079804680b33aac3239067166101461a58704809f04f42808139063203e472c86f10e2a0f6c0d48fe70589011e18c822d058a08940238b26807b00f409e404580e6100422d402d872619940e6402986ce003a00bc3930cca0cf2007c3590aaa0ee40288908800305b4123802d0b9a011402d828f00b2093c0148001005a003c2e8804f1e3e124c2aa83b100f200d400b40799832276c32f88c080b700b42e6804f092600b400780010ba200a478f80450baa044c2aa843d1cd2025c6348cad0a76276202cc02d001e04940004029801e00040168f1f009e011420281630e9a3b2c043802904c601642e68017892610f412783b1002e3ca445b843503de2ffa00bcb1f167214c4113801680b3003c01684050002058c04382631d96013c02285d11962197c2e68c691646320c1148cac809f0114016800f0ba2013c02d80590b9a1554147811300f2093c58e86010a3e262a03cc0011c7a00dc7658c5b0382) (ReplayFast.packedGroup 6 0xb60168002814b00d420540898456010a035c04b00d501be1c08059860e018a021c06f0b9a016404e804280a705cc03a404387b2014a00dc089003100562808e59002a1bbc0b986e500860112006c01b001a0b1200dc07f000a02d4052400d8006003400d40139e5229d2000c013000103160ff800080a30144000402d805a0f7a05fc37b000100960168024817727ac00040b985f60002058c02d096502b6016857a815700b439340a3805a182a050c6250001027e3a88000813b3a84000409b88ae000204cc02d1961025e0168e68812b038c000408f91b20002046ceef0001022e80b800081130684000408596d60002041c779000101fe122800080f700b478a40799cfa000203ac783000101ce57f800080e31cdc000405580aa0002037c02d05c5019601683b880c700b41dd405b805a0eda02cc02d1959015e016827280a700b4652404f805a094a026c02d0495012e0258000809300b41274047813a0002022c099000100f604d8000806b05f4000403380020154107809a801f000416d800f013900c60168270805f000475e8f2b1cea1e0c15b8388805b00042ea802d0c8e173c768846a805b1754001402b90ea22140d2887e80533af400040278002014c0c580988047050c015877c802303e419b4009812a310a003c0010022009c2028007004620342078009001600a477783b904e612cc4654029800200440138405081e0024014827300a21cda014c001001612ac00380290045009e0008027000e008c14584ab091a064400583c107fa03a483b812d022a409c1a58029821621e407c8018804f2e5c0004023800212ac00583788023002c001400986560002003c327000305b400080070052016a000c00700b6066c00080450119001e00380e7011a10147138000800f004403c80090046001c00c4023800200e40458101004603ec07b80eb090213a406780df02be029c4a480271d0e117c5f940278002057c0808039014e2a7c81a89491d0e05ec6d48bf2801300440458493011a009c0168009003100b60328000804f004403c80230596037a008c0270ba20232000c02d0002016a003c011000d00b6016803102da02342e8824701ca10d40178011005a12f401180db01a2140407a8e130c621ddc1ec876501060b9423e40318016042c072802d097a000421e841d004500b6000802d00b500be046812f027e3b2c073402d81ca0224000802f011a00b42cc8a0f01ce1014018812f0552174406d82cf0b9a03f2018c08901ca00b4745877b1ba202342e880db0cbe35fc076402d82da01e2000c001005300b4045400180020344008c5cd0119000600880e70002066c0468085005100460728033011203d40188131011a01fc3788715006a01cc76a80c901b6004406f40358baa0232019cbb5011900be02d843501c900b63a7808c804f036c0d580788047022c005808880370f6c00c40138e5205f40a4801313d5002e00583ed0045002e013801b1c9e00bc073802d0016039419a80da801700b400d802f01ce393c0118519004e12f40728bd9086a0534005402f9f0a008a016c01b00f100a61ec8082804f006c02d8bb50047006c0464021860e36a44c8401b9c96006c73e80c4803b017c07c807480330c642e680d71d42106a006c00d0099005e02f810a801f0e2c16c400d8c8e0232005c0df0aea0472004c5cd000f0f9406840058336000e001822d000a065404680070c8e012c1718009052e002c09e8131001e00341ac8393002e027413b8384802f065404680070c8e0b8c0258009052e0014001822d001604f4007800d06b20e4c6df86f10e2a04c40b98bda801f2364046400d800a10c4001822d030a001c0048297032a002c09e8131006236fc3778b0701b20c940078b43011a001c0028003045a0024005813d030a0a5c6df86f30dba003470b82770acd003e2c6808d0c8e0b8c6df86ef160e1bcc36e8031026208b401d804b059a0b8412f82951686028400680a3004e34f470b81d706e60bc41798279065a37ca005c0ad1e5e10f2004c007000608b4004813d1f9e02b2004c08d000e012c00c80050862065403b8009021a10340e78167032e3bbc08a9072801302340038003045a00ec025819500161bcc00480d88017097c03e8137054e0d62004c185011a001c001822d0076012c36e80a7004e074c1ae8e82800f0614001822d000a065418c80d9000e0024797813d005601ec37986ef0de21b745838715001610c40ad800f052e2fc4050800d0091003e0468e251ff605cc601816680173cbc09e825f011a04c414b804101de0a9c2a080571d5100260038003045a06540868009027204d409e8fcf052d00260868009032a013c0464009800e001421e8157000608b4133810d032a023473181670a4e13bc4ae4007830a03642c68005032a02341ac80070012043421e8e63012d00260ca808d000e1024007829504be002418c800b000a37b40ac848705ce017405d88d907e60a5c2ca820b015603cc289810b19920e340378938801f003c1ac400b832a0d641718393030a006400282c307721984005840907ba2422007c13305ce0a5a005c185003200a2004cf0506e1001e0c28359063200142188195011a04f409b8ed70de61bc43a987150e5a001c14385d3058610dc1cb9041021a0c541ae86b1052e059c07984fa800f)) (q (ReplayFast.packedGroup 6 0x3c00b8019182200ac011831280571a6c05080a300560c24759402b812602ea00cc011003a10f4004800b0032304c09f8546803313fc004800f002e283c00c8023868600aa00cc481003a003c05080090d36016c60386630046048400c8bfa804b004455f8abb142a283c525401d801e005c34d8009003a0d0c05c401d804a0002007c00d001e1084004800d0d36002c00e8033001e101400b840300f21a640528056801f0074004800b0d36003c05e8009005a1a6c31480931e9a02ec1888635005e01b2016c69b002e18dc016800d0bae004c02b402d8d3618ec188808b00110076008869b0012005c14c8da1069a00aa004c017005a00240038011001a101401f869b0a52003c01b803280130044016869b0012001c294801d015a240a01bc0111b41007627f80110a1a13cc6304009805a005c004808d00120074008869b0a52030c019860f177634341af834d01a6268421d401d80121a6c0078d8907ea41c2004c00d001216ec2e6809d1d5200f2004c0110d3600741af803700221a6c023809700120e74061889512062eec0d1887e808f004421e891512021a9c487401d80221a6c00e8529006700cc48589090d3e240a019c033125e1ab449040338d421a9c48f401d803a01c2016c0170d3601ec050806500c60164051835706160c240168007008e00cc008869b0a5201ac02180dd018208942868c2a808f00cc05389cc807f09b40094033802210f434d8529019a030410b850d001203445fa402d800e00440318309061602ac29481190a65005e01688d7002e232c35086a70d4a235446788d316f61b140194017802e1a6c0318059007d00b634d8047005a003a023c0170d36012402388ca809300440068421119e100c35786ad11a602d446a404780de018c01fc309006721e4457806100d900b61e285bb09b2011a00bc011001a024c34d800b002e235c3158d89001e01e405d84031cde235406a83ab06c6232c18286ab11a5005e0068687005a173400b402d805a234c35288cb038a11ec43c402d801a1a6c6868f4d147e231c0fe88af11a217347ea402b806a161404f401d8022002c0284017919e235c35186a70d3e234c46582a511a9004600e815b005600b407c801101d20124015803f005a1cbc00b803280930f945c783db00fe2e1a008c02b005a010c00e812f01be101c00887ad0de21c541f28ec719ea176c67c4011803a056c00e8155008600b470386f10e2a00ac00e812f01be004476383e51832176c60a4011805a004402480df080201742c5823d005a0f6c1f28cdb0bb6335a024c3db196d004600e803f005a037c00880431c0e1bc438a802b025e012476383e51986176c65f4049808600b470386f10e2a1bcc6ee802b003a04bc1c980be8063004c5b4401d80620074016803f01be02547f7830d00ce010c20088cb115e017414885b5118900c600e802d007e037c04a8fef06060b7400b872f080e012401880a900821e5c200809308722d7c02e4049803a00b401f80170e5e101c02b401d803a00b407c802a803b0074015c03f005a007e04e842e803b0074016804301be100401f849301d200cc192801f110a1444007888b005621fc1ce8399009a222432180491a1a221c30186690f6a1e9c1f2863280930124026c02d008600fc06f801d01d200cc200801f110a1444007888b005621fc1ce887506b6129c43e80d3110202dc60c404981d2037c200801f110a1444007888b111200b4021803f003a00cc015887f07220e7419284930cf221f2015c32500860164031830b069e0d5c43b888710fa222404482252039007e01f80e90066007406f840109ce00ac00f9000803b007443c403380ca02c443f401d803a00fc01988c7111e038c074806511960ccc61a403381be00cc28e85db119e18f40734033807e037c200840701c601940638d0d1196003c46988d70d4a312a00ec02d007e037c200887901c6012405980e501d622bc019804d009e0b042ed8d0d00b2007446988cb0d4a036c46b40eb80c200b2072c03f057630aa059c04303be0894457803306020132024c02d007e037c43c8043111e0c9446380b301d203940ef8225115e00cc02c804d0092232c1b482d7061e15a446982f908f21a9446788d70a22163a074c5d101bd039e23c88d281cb21e444780e3118e02cc249832505ee293415140e381f200b206fc03f000500b6016803d080216d402e402f87ca0f6c0178cd680d700e403540db801e16cc1fc40638142018a02cc0a100b1036601c80c900d5035e049801a81a323ac0598880809f00cc027403f8e9e0032009c0130106000a009c5cd002500de003852880270344009803712e5004e068803f01a21cbc041804900863ca408980170026272419b893a80270124009804281a3020c0038260819f00dc0ab8e968197033c065806a803300ec068801880430b74039804b0072033c022806b00ae0c040108117040501a6013807305e1019e1848fee807b012c01e405f80d209ac00c404f80be013a026c05f0099012602f80488033019c00c406980d20062035c06b003101b6036801881a3041c00c40cf820a0062065c23f003103260808018806f00dc00c40398072006201dc03b0031012e025801880430b5c010405180a205c2063c401057102d635a847680cf012c0334069809601a2040c0810019) (ReplayFast.packedGroup 5 0x280030016000400880070046035a003c0030002002c008813914b6035a002c005000e000c000800b0012296c6228a0f0019001600180070002002c0028023003a009c27a80d7002e0242001c003013d003606b8bee8013002c0028501001201f2005c007001e2e340b6800500522e44240809d170e0efc20a84c9098a1e02004cd93005900160b980450007012c000c00100060f6c0044003800200547544001808601fc00080210032311a000c021000a006c0448001005e2da40058003171a13a445c802b060e013a002c00d0b32007c00080130009008600680210e221bb4703859900fe004c1f140218036140407c80530041006e006859900260f6c00d80430052000403f8024805f00342cc8012801b091c168800d005d0006000852080230044236400d8bae0032016c001035900ae0008902805300445c540278022339a004c00919b500960088ce88047004455d4021800206ba00dc01119a500562ed800c800b00245c940038a460032000c001000a17440048001000602c40408b930022002404c8001003631ec676802101f2089400a40218006035c0048acc8037000c00080b105820104046815303e200a40048093159a336c1ed801a803f002467b4017802203d460840038ba2002400b80110012000400180b102ae33b460c8a0f1725000e00480010162000c5c98405007e021a001c0090006005e0038cf28007002460c80110012193a000c0090006008456680170002306200bc01f00060084008800919da002c00b40218ba2003200fc0030106000c00c8b8707b60024008800d000600845ae8b8717162e4c291800b171a120450a838f009600f406480d9003e011406281d1041e05fc27484490f0204bc0af89b915460ddc5c04021801200440068003170e2e4c291800b171a2e2c05780c5087a3844748401f8096178c0224019806a01d200bca0f19e5000e0ca8003002e01fc217401781c2000e00b8011000600f413b804b008a024c6218a5b1892017c00d803b17de30ac5ec86f30dba3efc61640038006033c5b44003803e0e3c61a8003006201dc02b804b011e024c0108a5b003201a2010c011186a000c018801d028601dc7ad401d8022310a00cc011004e012c03980390b2e008406585e903b9000e001801780121764625400f82da004a004c011002e1a6c004800b001e028400e843d00320d540da81bf0386016c04d821a8033003c0048019001a101404281bd08450066008801d087a003c004800b004a0064708889700222d745c580930282027c0138b8100aa0c8200cc0110012002c00e8025087a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25271 : (runProg 6 (evenMask 217) (s25271,get4 s25271 0) p25271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h77 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s25271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4292,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z6018,Z933,Z933⟩,⟨(R u101 Z1933 101),(R Z7223 u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2946⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4742 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1180,(R Z6418 u85 85),Z1180,Z1180⟩,⟨(R u37 Z2278 37),Z7543,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3208⟩,⟨⟨Z602,(R (R Z4850 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1422 91),Z6725,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),Z7782,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3390⟩,⟨⟨(R u77 Z754 77),Z5334,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1586 91),(R (R Z6982 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2684 120),Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4444,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z6090,Z989,Z989⟩,⟨(R u120 Z2051 120),Z7267,(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u121 Z2982 121)⟩,⟨⟨Z406,(R (R Z4766 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1248 u72 72),Z6498,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2353 u38 38),(R Z7629 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3268⟩,⟨⟨(R u77 Z657 77),(R (R Z4888 u8 8) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u77 Z1489 77),(R Z6817 u85 85),(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2477,Z7836,Z2477,Z2477⟩,Z3512⟩,⟨⟨Z789,(R Z5462 u22 22),Z789,Z789⟩,⟨Z1628,Z7010,Z1628,Z1628⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4552,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z6158,Z1030,Z1030⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7445 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3105⟩,⟨⟨Z488,(R (R Z4797 u8 8) u72 72),Z488,Z488⟩,⟨Z1350,(R (R Z6553 u34 34) u98 98),Z1350,Z1350⟩,⟨Z2389,(R (R Z7694 u34 34) u98 98),Z2389,Z2389⟩,Z3300⟩,⟨⟨Z690,(R Z4957 u22 22),Z690,Z690⟩,⟨Z1527,Z6850,Z1527,Z1527⟩,Z2571,Z3569⟩,⟨⟨Z816,Z5674,Z816,Z816⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u119 (R Z2858 u103 103) 119),Z3886⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4672,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1133,Z6334,Z1133,Z1133⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7474,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3173⟩,⟨⟨(R u91 Z544 91),(R (R Z4823 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z6610,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),(R (R Z7744 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3351⟩,⟨⟨Z710,Z5106,Z710,Z710⟩,⟨Z1547,Z6909,Z1547,Z1547⟩,Z2630,Z3661⟩,⟨⟨Z898,Z5958,Z898,Z898⟩,⟨(R u44 (R u36 Z1836 36) 44),Z7142,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u120 Z2911 120),(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z6042,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),Z7239,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z298 u69 69),(R (R Z4749 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 Z1193 119),(R Z6438 u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z2313 101),(R (R (R Z7589 u34 34) u85 85) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3232 u55 55)⟩,⟨⟨Z612,(R (R Z4857 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1426 91),(R (R Z6754 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),Z7788,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3456⟩,⟨⟨Z760,Z5405,Z760,Z760⟩,⟨(R u91 Z1596 91),(R (R Z6993 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2697 u100 100),Z3780⟩⟩,⟨⟨⟨Z35,Z4464,Z35,Z35⟩,⟨Z1005,Z6114,Z1005,Z1005⟩,⟨(R u121 Z2100 121),Z7282,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4777 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6533 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R (R Z7646 u34 34) u98 98),Z2368,Z2368⟩,Z3276⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4896 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1503,(R (R Z6829 u34 34) u98 98),Z1503,Z1503⟩,(R Z2484 u108 108),Z3521⟩,⟨⟨(R Z799 u8 8),(R Z5478 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1640,Z7015,Z1640,Z1640⟩,(R u120 Z2793 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4612,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1035,(R (R Z6194 u34 34) u98 98),Z1035,Z1035⟩,⟨(R u44 Z2175 44),(R (R Z7450 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z3123 57)⟩,⟨⟨Z499,(R (R (R Z4801 u8 8) u22 22) u72 72),Z499,Z499⟩,⟨Z1354,(R (R Z6560 u34 34) u98 98),Z1354,Z1354⟩,⟨Z2404,Z7700,Z2404,Z2404⟩,(R u120 Z3304 120)⟩,⟨⟨(R u77 Z698 77),Z5021,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1533,Z6857,Z1533,Z1533⟩,Z2585,Z3589⟩,⟨⟨(R Z825 u72 72),Z5736,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u36 Z1773 36),Z7120,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u120 (R u119 Z2889 119) 120),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4692,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1139,Z6354,Z1139,Z1139⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7502 u34 34) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3181⟩,⟨⟨(R u91 Z554 91),(R (R Z4827 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z6626,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),(R (R Z7755 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3357⟩,⟨⟨Z714,Z5175,Z714,Z714⟩,⟨Z1552,(R (R Z6936 u34 34) u98 98),Z1552,Z1552⟩,Z2647,Z3689⟩,⟨⟨Z910,(R Z5978 u85 85),Z910,Z910⟩,⟨(R u37 Z1880 37),Z7149,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121),(R Z4063 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4352 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),Z6054,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1960 37),(R (R Z7251 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z4754 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,(R (R Z6456 u34 34) u98 98),Z1206,Z1206⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u119 Z3245 119)⟩,⟨⟨(R Z616 u108 108),(R (R Z4873 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1430 91),Z6782,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,Z7804,Z2463,Z2463⟩,Z3470⟩,⟨⟨(R u77 Z765 77),(R Z5431 u22 22),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1614,(R (R Z6998 u34 34) u98 98),Z1614,Z1614⟩,(R u119 (R u101 Z2729 101) 119),Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R (R Z6132 u34 34) u98 98),Z1018,Z1018⟩,⟨Z2117,(R (R Z7424 u34 34) u98 98),Z2117,Z2117⟩,(R u44 Z3069 44)⟩,⟨⟨Z465,(R (R Z4785 u8 8) u72 72),Z465,Z465⟩,⟨Z1321,(R (R Z6537 u34 34) u98 98),Z1321,Z1321⟩,⟨Z2376,(R (R Z7651 u34 34) u98 98),Z2376,Z2376⟩,(R Z3288 u56 56)⟩,⟨⟨Z682,(R Z4906 u22 22),Z682,Z682⟩,⟨Z1510,(R (R Z6839 u34 34) u98 98),Z1510,Z1510⟩,(R u57 Z2490 57),Z3545⟩,⟨⟨(R Z803 u8 8),(R Z5492 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,Z7030,Z1648,Z1648⟩,(R u120 (R u119 Z2833 119) 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z6222,Z1039,Z1039⟩,⟨(R Z2217 u108 108),Z7456,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z507,(R (R (R Z4807 u8 8) u22 22) u72 72),Z507,Z507⟩,⟨Z1358,Z6578,Z1358,Z1358⟩,⟨Z2415,(R (R Z7733 u34 34) u98 98),Z2415,Z2415⟩,(R u120 Z3308 120)⟩,⟨⟨(R u77 Z702 77),Z5029,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1538,Z6870,Z1538,Z1538⟩,(R Z2591 u98 98),Z3602⟩,⟨⟨(R Z829 u72 72),Z5793,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1815 u100 100),(R (R Z7132 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u120 (R u119 Z2893 119) 120),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4728,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1144 u85 85),Z6370,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7523 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3199⟩,⟨⟨Z565,(R (R Z4835 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1393 91),Z6678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2440 44),(R (R Z7760 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3376⟩,⟨⟨Z723,Z5201,Z723,Z723⟩,⟨(R u27 Z1560 27),(R (R Z6949 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2656,Z3727⟩,⟨⟨Z921,(R (R Z5992 u34 34) u98 98),Z921,Z921⟩,⟨(R (R u37 Z1888 37) u38 38),Z7193,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2937 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4416,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z6070,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),(R (R Z7256 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4760 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1232,Z6478,Z1232,Z1232⟩,⟨Z2345,(R Z7604 u85 85),Z2345,Z2345⟩,Z3260⟩,⟨⟨(R u77 Z648 77),(R (R Z4882 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1470 u13 13),Z6792,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2470,Z7809,Z2470,Z2470⟩,Z3491⟩,⟨⟨Z775,(R Z5443 u22 22),Z775,Z775⟩,⟨Z1623,Z7004,Z1623,Z1623⟩,Z2753,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,Z6140,Z1026,Z1026⟩,⟨Z2162,Z7438,Z2162,Z2162⟩,Z3100⟩,⟨⟨Z480,(R (R Z4792 u8 8) u72 72),Z480,Z480⟩,⟨Z1330,(R (R Z6546 u34 34) u98 98),Z1330,Z1330⟩,⟨Z2380,(R (R Z7689 u34 34) u98 98),Z2380,Z2380⟩,(R u120 Z3295 120)⟩,⟨⟨Z686,Z4913,Z686,Z686⟩,⟨Z1519,(R (R Z6844 u34 34) u98 98),Z1519,Z1519⟩,Z2541,Z3563⟩,⟨⟨Z809,Z5625,Z809,Z809⟩,⟨Z1656,(R (R Z7072 u34 34) u98 98),Z1656,Z1656⟩,(R u120 (R u119 Z2839 119) 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1065 u22 22),(R (R Z6310 u34 34) u98 98),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u44 Z2224 44),Z7462,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z511,(R (R Z4813 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1380 91),Z6590,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,(R (R Z7738 u34 34) u98 98),Z2424,Z2424⟩,Z3317⟩,⟨⟨(R u77 Z706 77),(R Z5089 u22 22),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1543,Z6902,Z1543,Z1543⟩,(R Z2619 u55 55),Z3615⟩,⟨⟨(R u65 Z866 65),Z5805,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7137,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u120 Z2899 120),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1149,Z6398,Z1149,Z1149⟩,⟨(R u44 Z2242 44),(R (R Z7528 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3204⟩,⟨⟨(R u44 Z583 44),(R (R Z4842 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1398 27),Z6720,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,(R (R Z7767 u34 34) u98 98),Z2444,Z2444⟩,Z3384⟩,⟨⟨(R Z750 u13 13),Z5282,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u27 Z1572 27),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u36 Z2663 36),Z3746⟩,⟨⟨Z926,Z6006,Z926,Z926⟩,⟨(R u101 Z1898 101),Z7201,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2941 121),Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4296,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z6026,Z934,Z934⟩,⟨(R u101 Z1934 101),(R Z7226 u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4743 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u119 Z1181 119),(R Z6426 u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z2304 101),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3209⟩,⟨⟨Z603,(R (R Z4852 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1423 91),Z6726,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7784,Z2449,Z2449⟩,Z3413⟩,⟨⟨Z755,Z5337,Z755,Z755⟩,⟨(R u91 Z1590 91),Z6983,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2686 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z6098,Z992,Z992⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z7269,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,Z2998⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6500,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z7633 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3270⟩,⟨⟨(R u77 Z660 77),(R (R Z4889 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R Z1495 u85 85),(R (R Z6819 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2481,Z3515⟩,⟨⟨Z790,(R Z5463 u22 22),Z790,Z790⟩,⟨Z1629,Z7011,Z1629,Z1629⟩,(R u120 Z2790 120),Z3854⟩⟩,⟨⟨⟨Z88,Z4592,Z88,Z88⟩,⟨Z1031,Z6166,Z1031,Z1031⟩,⟨(R Z2168 u98 98),(R (R Z7447 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z3106 57)⟩,⟨⟨Z491,(R (R Z4798 u8 8) u72 72),Z491,Z491⟩,⟨Z1351,(R (R Z6554 u34 34) u98 98),Z1351,Z1351⟩,⟨Z2392,(R (R Z7696 u34 34) u98 98),Z2392,Z2392⟩,(R u120 Z3301 120)⟩,⟨⟨Z691,(R Z4959 u22 22),Z691,Z691⟩,⟨Z1528,Z6851,Z1528,Z1528⟩,Z2574,Z3570⟩,⟨⟨Z819,Z5675,Z819,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7108 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 (R u119 Z2886 119) 120),Z3888⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4676,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,Z6338,Z1135,Z1135⟩,⟨(R u44 Z2229 44),Z7478,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3174⟩,⟨⟨(R u91 Z546 91),(R (R Z4824 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),Z6612,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),(R (R Z7745 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3352⟩,⟨⟨Z711,Z5140,Z711,Z711⟩,⟨Z1548,Z6911,Z1548,Z1548⟩,(R u119 Z2632 119),Z3663⟩,⟨⟨(R Z904 u22 22),Z5962,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u36 Z1837 36),Z7144,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z2929 57),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4320 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z6046,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),Z7242,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z300,(R (R Z4750 u8 8) u72 72),Z300,Z300⟩,⟨(R u119 Z1194 119),(R Z6446 u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z2316 101),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z613 u108 108),(R (R Z4858 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1427 91),Z6756,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z7790,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3458⟩,⟨⟨(R u77 Z761 77),Z5406,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u91 Z1597 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4468,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z6118 u85 85),Z1008,Z1008⟩,⟨(R u121 Z2102 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R (R Z4781 u8 8) u72 72),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6534 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2370,(R (R Z7647 u34 34) u98 98),Z2370,Z2370⟩,Z3277⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4901 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1504,Z6830,Z1504,Z1504⟩,Z2485,Z3522⟩,⟨⟨Z800,(R Z5479 u22 22),Z800,Z800⟩,⟨Z1644,Z7022,Z1644,Z1644⟩,(R u120 Z2794 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,(R (R Z6196 u34 34) u98 98),Z1036,Z1036⟩,⟨Z2207,(R (R Z7452 u34 34) u98 98),Z2207,Z2207⟩,(R u121 Z3132 121)⟩,⟨⟨Z501,(R (R (R Z4802 u8 8) u22 22) u72 72),Z501,Z501⟩,⟨Z1355,(R (R Z6566 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2409,Z7702,Z2409,Z2409⟩,(R u120 Z3305 120)⟩,⟨⟨(R u77 Z699 77),Z5022,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1534,Z6858,Z1534,Z1534⟩,(R Z2588 u98 98),Z3591⟩,⟨⟨Z826,Z5741,Z826,Z826⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7128 u34 34) u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u120 (R u119 Z2890 119) 120),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4700,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1140,Z6358,Z1140,Z1140⟩,⟨(R u44 Z2233 44),Z7506,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3193⟩,⟨⟨(R u91 Z555 91),(R (R Z4829 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z6654,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2437,(R (R Z7756 u34 34) u98 98),Z2437,Z2437⟩,Z3372⟩,⟨⟨Z715,Z5177,Z715,Z715⟩,⟨Z1553,Z6937,Z1553,Z1553⟩,Z2649,Z3690⟩,⟨⟨Z911,Z5982,Z911,Z911⟩,⟨(R u37 Z1881 37),Z7151,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2933 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4360 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R (R Z6062 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),(R (R Z7252 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z4755 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z6458,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2329,(R (R (R Z7596 u34 34) u85 85) u98 98),Z2329,Z2329⟩,Z3247⟩,⟨⟨(R Z617 u108 108),(R (R Z4874 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1446,(R (R Z6783 u34 34) u98 98),Z1446,Z1446⟩,⟨Z2464,Z7805,Z2464,Z2464⟩,Z3471⟩,⟨⟨(R u77 Z766 77),(R Z5432 u22 22),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1620,(R (R Z7000 u34 34) u98 98),Z1620,Z1620⟩,(R u101 Z2732 101),Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4520,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z6134,Z1019,Z1019⟩,⟨Z2124,Z7426,Z2124,Z2124⟩,Z3074⟩,⟨⟨Z471,(R (R Z4786 u8 8) u72 72),Z471,Z471⟩,⟨Z1324,(R (R Z6538 u34 34) u98 98),Z1324,Z1324⟩,⟨Z2377,Z7674,Z2377,Z2377⟩,(R Z3290 u56 56)⟩,⟨⟨Z683,Z4907,Z683,Z683⟩,⟨Z1512,(R (R Z6840 u34 34) u98 98),Z1512,Z1512⟩,(R u121 Z2516 121),Z3546⟩,⟨⟨Z804,(R Z5506 u22 22),Z804,Z804⟩,⟨Z1652,(R (R Z7043 u34 34) u98 98),Z1652,Z1652⟩,(R u120 (R u119 Z2834 119) 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1040,Z6230,Z1040,Z1040⟩,⟨(R Z2219 u108 108),Z7457,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z508,(R (R (R Z4810 u8 8) u22 22) u72 72),Z508,Z508⟩,⟨(R u27 Z1377 27),Z6582,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R (R Z7735 u34 34) u98 98),Z2418,Z2418⟩,Z3309⟩,⟨⟨(R u77 Z703 77),Z5033,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1539,(R (R Z6891 u34 34) u98 98),Z1539,Z1539⟩,(R Z2592 u98 98),Z3603⟩,⟨⟨Z830,Z5796,Z830,Z830⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z7133 u34 34) u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u120 (R u119 Z2894 119) 120),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4732,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1145 u85 85),Z6378,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2239 44),(R (R Z7525 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3200⟩,⟨⟨Z576,(R (R Z4836 u8 8) u72 72),Z576,Z576⟩,⟨Z1394,Z6690,Z1394,Z1394⟩,⟨(R u44 Z2441 44),(R (R Z7762 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3378⟩,⟨⟨Z724,(R Z5211 u22 22),Z724,Z724⟩,⟨(R u27 Z1564 27),Z6950,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u36 Z2657 36),Z3742⟩,⟨⟨Z922,Z5994,Z922,Z922⟩,⟨(R u101 Z1890 101),Z7194,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2938 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z6078,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,Z7257,Z2011,Z2011⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u120 Z1240 120),Z6482,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2348,(R Z7606 u85 85),Z2348,Z2348⟩,Z3264⟩,⟨⟨(R u77 Z650 77),(R (R Z4883 u8 8) u72 72),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u77 Z1476 77),(R (R Z6796 u34 34) u98 98),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2471,Z7811,Z2471,Z2471⟩,Z3493⟩,⟨⟨Z777,(R Z5445 u22 22),Z777,Z777⟩,⟨Z1624,Z7005,Z1624,Z1624⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z6146,Z1027,Z1027⟩,⟨(R (R Z2164 u98 98) u108 108),Z7439,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨Z481,(R (R Z4793 u8 8) u72 72),Z481,Z481⟩,⟨Z1344,(R (R Z6548 u34 34) u98 98),Z1344,Z1344⟩,⟨Z2381,(R (R Z7691 u34 34) u98 98),Z2381,Z2381⟩,Z3297⟩,⟨⟨Z687,Z4946,Z687,Z687⟩,⟨(R Z1522 u22 22),(R (R Z6845 u34 34) u98 98),(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2554,Z3564⟩,⟨⟨Z810,Z5636,Z810,Z810⟩,⟨Z1657,Z7073,Z1657,Z1657⟩,(R u120 (R u119 Z2841 119) 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1066 u22 22),(R (R Z6312 u34 34) u98 98),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7463,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3155⟩,⟨⟨Z512,(R (R Z4814 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1381 91),Z6598,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,(R (R Z7740 u34 34) u98 98),Z2427,Z2427⟩,Z3325⟩,⟨⟨(R u77 Z707 77),(R Z5091 u22 22),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1544,Z6906,Z1544,Z1544⟩,(R u119 Z2621 119),Z3616⟩,⟨⟨(R u65 Z872 65),Z5820,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7139,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u120 Z2902 120),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4737 u8 8) u72 72),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1150,(R Z6402 u85 85),Z1150,Z1150⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7530 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3205⟩,⟨⟨Z592,(R (R Z4843 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1401 27),(R (R Z6721 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,Z7770,Z2445,Z2445⟩,Z3385⟩,⟨⟨(R u77 Z751 77),Z5292,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1580 91),(R Z6962 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u36 Z2667 36),Z3747⟩,⟨⟨Z930,Z6010,Z930,Z930⟩,⟨(R u101 Z1899 101),(R (R Z7205 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2943 121),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4304,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z6030,Z935,Z935⟩,⟨(R u101 Z1935 101),(R (R Z7228 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4744 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u119 Z1183 119),(R Z6430 u85 85),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z2307 101),(R Z7579 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210⟩,⟨⟨Z605,(R (R Z4853 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1424 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2450,Z7786,Z2450,Z2450⟩,Z3415⟩,⟨⟨Z758,Z5354,Z758,Z758⟩,⟨(R u91 Z1591 91),Z6986,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z6102,Z1001,Z1001⟩,⟨(R u121 Z2093 121),Z7271,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4770 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6514,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2355 u38 38),(R (R Z7643 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3271⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4891 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1500,Z6821,Z1500,Z1500⟩,(R Z2482 u108 108),Z3517⟩,⟨⟨Z793,(R Z5473 u22 22),Z793,Z793⟩,⟨Z1635,Z7012,Z1635,Z1635⟩,(R u120 Z2791 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,Z6178,Z1032,Z1032⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7448 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z497,(R (R (R Z4799 u8 8) u22 22) u72 72),Z497,Z497⟩,⟨Z1352,(R (R Z6555 u34 34) u98 98),Z1352,Z1352⟩,⟨Z2401,Z7697,Z2401,Z2401⟩,Z3302⟩,⟨⟨(R Z692 u13 13),(R Z4963 u22 22),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1530,Z6853,Z1530,Z1530⟩,Z2580,Z3574⟩,⟨⟨Z822,Z5677,Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7118 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 (R u119 Z2887 119) 120),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4684,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1137,Z6346,Z1137,Z1137⟩,⟨(R u44 Z2230 44),Z7482,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3178⟩,⟨⟨(R u91 Z548 91),(R (R Z4825 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z6614,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),(R (R Z7747 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3353⟩,⟨⟨Z712,Z5146,Z712,Z712⟩,⟨Z1549,Z6916,Z1549,Z1549⟩,(R u119 Z2639 119),Z3668⟩,⟨⟨(R Z906 u22 22),Z5970,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7146,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u121 Z2930 121),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4328 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),(R Z6050 u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1957 u98 98),(R (R Z7248 u34 34) u98 98),(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u57 Z2955 57)⟩,⟨⟨Z320,(R (R Z4752 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1195 u85 85),Z6450,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,Z3234⟩,⟨⟨(R Z614 u108 108),(R (R Z4868 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1428 91),Z6760,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),Z7795,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3465⟩,⟨⟨(R u77 Z763 77),Z5409,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u91 Z1598 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2710 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1011,Z6122,Z1011,Z1011⟩,⟨(R u121 Z2106 121),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R (R Z4783 u8 8) u72 72),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6535 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2371,(R (R Z7648 u34 34) u98 98),Z2371,Z2371⟩,Z3280⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4902 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1506,Z6831,Z1506,Z1506⟩,(R Z2486 u108 108),Z3524⟩,⟨⟨(R Z801 u8 8),(R Z5480 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1645,Z7026,Z1645,Z1645⟩,(R u120 Z2795 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z6198,Z1037,Z1037⟩,⟨Z2211,Z7453,Z2211,Z2211⟩,(R u121 Z3136 121)⟩,⟨⟨Z504,(R (R (R Z4804 u8 8) u22 22) u72 72),Z504,Z504⟩,⟨Z1356,(R (R Z6568 u34 34) u98 98),Z1356,Z1356⟩,⟨Z2412,Z7704,Z2412,Z2412⟩,Z3306⟩,⟨⟨(R u77 Z700 77),Z5023,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1535,Z6860,Z1535,Z1535⟩,Z2589,Z3596⟩,⟨⟨(R Z827 u72 72),Z5789,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7129 u34 34) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u120 (R u119 Z2891 119) 120),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z4704,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1141,(R (R Z6362 u34 34) u98 98),Z1141,Z1141⟩,⟨(R u44 Z2235 44),(R (R Z7512 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3194⟩,⟨⟨(R u91 Z557 91),(R (R Z4831 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z6658,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2438,(R (R Z7758 u34 34) u98 98),Z2438,Z2438⟩,Z3373⟩,⟨⟨Z716,Z5191,Z716,Z716⟩,⟨(R u27 Z1554 27),Z6938,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u36 Z2650 36),Z3694⟩,⟨⟨Z914,Z5986,Z914,Z914⟩,⟨(R u37 Z1883 37),Z7191,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2934 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4368 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),(R (R Z6064 u34 34) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),(R (R Z7253 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4757 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z6462,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2341,(R Z7597 u85 85),Z2341,Z2341⟩,(R u119 Z3251 119)⟩,⟨⟨(R u77 Z645 77),(R (R Z4875 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1447,Z6784,Z1447,Z1447⟩,⟨Z2465,Z7807,Z2465,Z2465⟩,Z3472⟩,⟨⟨Z768,(R Z5436 u22 22),Z768,Z768⟩,⟨Z1621,Z7001,Z1621,Z1621⟩,(R u119 (R u101 Z2738 101) 119),Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1021,Z6136,Z1021,Z1021⟩,⟨(R u44 Z2130 44),(R (R Z7434 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z3093⟩,⟨⟨Z475,(R (R Z4788 u8 8) u72 72),Z475,Z475⟩,⟨Z1328,(R (R Z6539 u34 34) u98 98),Z1328,Z1328⟩,⟨Z2378,Z7675,Z2378,Z2378⟩,Z3291⟩,⟨⟨Z684,Z4908,Z684,Z684⟩,⟨Z1513,(R (R Z6842 u34 34) u98 98),Z1513,Z1513⟩,(R u121 Z2529 121),Z3550⟩,⟨⟨Z806,Z5591,Z806,Z806⟩,⟨Z1653,Z7044,Z1653,Z1653⟩,(R u120 (R u119 Z2836 119) 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z6294,Z1041,Z1041⟩,⟨(R Z2220 u108 108),Z7458,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z509,(R (R (R Z4811 u8 8) u22 22) u72 72),Z509,Z509⟩,⟨(R u91 Z1378 91),Z6586,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,(R (R Z7736 u34 34) u98 98),Z2420,Z2420⟩,(R u120 Z3310 120)⟩,⟨⟨(R u77 Z704 77),Z5039,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1540,Z6892,Z1540,Z1540⟩,(R Z2593 u98 98),Z3613⟩,⟨⟨(R u1 Z836 1),Z5799,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u36 Z1824 36),(R (R Z7134 u34 34) u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u120 (R u119 Z2895 119) 120),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4733 u8 8) u72 72),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1147,Z6386,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7526 u34 34) u98 98),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3202⟩,⟨⟨(R u44 Z578 44),(R (R Z4838 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1395 27),Z6698,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),(R (R Z7763 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3380⟩,⟨⟨Z732,(R Z5213 u22 22),Z732,Z732⟩,⟨(R u27 Z1565 27),Z6951,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u36 Z2661 36),Z3743⟩,⟨⟨Z923,Z5996,Z923,Z923⟩,⟨(R u101 Z1891 101),Z7196,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z6082,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z2016 36),Z7260,(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4762 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u120 Z1242 120),(R (R Z6494 u34 34) u98 98),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2350 u38 38),(R Z7611 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨(R u77 Z651 77),(R (R Z4886 u8 8) u72 72),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1477,Z6800,Z1477,Z1477⟩,⟨Z2475,Z7812,Z2475,Z2475⟩,Z3495⟩,⟨⟨Z783,(R Z5452 u22 22),Z783,Z783⟩,⟨Z1626,Z7006,Z1626,Z1626⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4544,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,Z6150,Z1028,Z1028⟩,⟨(R (R Z2165 u98 98) u108 108),Z7440,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z482,(R (R Z4794 u8 8) u72 72),Z482,Z482⟩,⟨Z1345,(R (R Z6550 u34 34) u98 98),Z1345,Z1345⟩,⟨Z2382,(R (R Z7692 u34 34) u98 98),Z2382,Z2382⟩,(R u120 Z3298 120)⟩,⟨⟨Z688,(R Z4953 u22 22),Z688,Z688⟩,⟨(R Z1524 u22 22),(R (R Z6847 u34 34) u98 98),(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R Z2562 u34 34),Z3566⟩,⟨⟨Z813,Z5656,Z813,Z813⟩,⟨Z1658,Z7074,Z1658,Z1658⟩,(R u119 Z2845 119),Z3883⟩⟩,⟨⟨⟨Z139,Z4664,Z139,Z139⟩,⟨(R Z1067 u22 22),Z6314,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u44 Z2226 44),Z7465,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),(R (R Z4815 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z6599,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),(R (R Z7742 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3326⟩,⟨⟨Z708,(R Z5095 u22 22),Z708,Z708⟩,⟨Z1545,(R (R Z6907 u34 34) u98 98),Z1545,Z1545⟩,(R u119 Z2626 119),Z3619⟩,⟨⟨(R Z878 u85 85),Z5854,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u36 Z1828 36),Z7140,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u120 Z2904 120),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z4738 u8 8) u72 72),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1151,(R (R (R Z6410 u34 34) u85 85) u98 98),Z1151,Z1151⟩,⟨(R u44 Z2246 44),Z7534,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3206⟩,⟨⟨Z593,(R (R Z4846 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1403 27),Z6722,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),Z7771,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3386⟩,⟨⟨(R u77 Z752 77),(R Z5318 u22 22),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1584 91),(R Z6966 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u120 Z2678 120),Z3749⟩,⟨⟨Z931,Z6014,Z931,Z931⟩,⟨(R u101 Z1901 101),Z7207,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2944 121),Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z6034,Z936,Z936⟩,⟨(R u101 Z1939 101),(R (R Z7238 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4748 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u119 Z1184 119),(R Z6434 u85 85),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R (R Z7588 u34 34) u85 85) u98 98),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,Z3211⟩,⟨⟨Z608,(R (R Z4856 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1425 91),Z6739,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2451,Z7787,Z2451,Z2451⟩,Z3417⟩,⟨⟨Z759,Z5403,Z759,Z759⟩,⟨(R u91 Z1592 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2691 120),Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4460,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z6110,Z1002,Z1002⟩,⟨(R u121 Z2096 121),Z7278,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z4776 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6518,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R (R Z7644 u34 34) u98 98),Z2367,Z2367⟩,Z3274⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4892 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1501,Z6823,Z1501,Z1501⟩,(R Z2483 u108 108),Z3519⟩,⟨⟨(R Z798 u8 8),(R Z5474 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1636,Z7013,Z1636,Z1636⟩,(R u120 Z2792 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4600,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1034,(R Z6182 u85 85),Z1034,Z1034⟩,⟨Z2170,(R (R Z7449 u34 34) u98 98),Z2170,Z2170⟩,(R u57 Z3118 57)⟩,⟨⟨Z498,(R (R (R Z4800 u8 8) u22 22) u72 72),Z498,Z498⟩,⟨Z1353,(R (R Z6558 u34 34) u98 98),Z1353,Z1353⟩,⟨Z2402,Z7699,Z2402,Z2402⟩,Z3303⟩,⟨⟨(R Z694 u13 13),(R Z4964 u22 22),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1531,Z6855,Z1531,Z1531⟩,Z2582,Z3575⟩,⟨⟨(R Z824 u72 72),Z5691,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1765,Z7119,Z1765,Z1765⟩,(R u120 (R u119 Z2888 119) 120),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4688,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1138,(R Z6350 u85 85),Z1138,Z1138⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7485,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3180⟩,⟨⟨(R u91 Z550 91),(R (R Z4826 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z6618,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R (R Z7754 u34 34) u98 98),Z2435,Z2435⟩,Z3355⟩,⟨⟨Z713,Z5158,Z713,Z713⟩,⟨Z1551,Z6935,Z1551,Z1551⟩,Z2644,Z3670⟩,⟨⟨(R Z908 u22 22),Z5974,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1879 37),Z7147,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4348 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),(R Z6052 u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),(R (R Z7249 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R Z6454 u34 34) u98 98),Z1201,Z1201⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z615 u108 108),(R (R Z4869 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1429 91),Z6761,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z7803,Z2455,Z2455⟩,Z3469⟩,⟨⟨(R u77 Z764 77),(R Z5420 u22 22),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1606,(R (R Z6997 u34 34) u98 98),Z1606,Z1606⟩,(R u37 Z2719 37),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z6130 u34 34) u98 98),Z1016,Z1016⟩,⟨Z2112,(R Z7414 u85 85),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z459,(R (R (R Z4784 u8 8) u22 22) u72 72),Z459,Z459⟩,⟨Z1307,(R (R Z6536 u34 34) u98 98),Z1307,Z1307⟩,⟨Z2374,(R (R Z7649 u34 34) u98 98),Z2374,Z2374⟩,Z3283⟩,⟨⟨Z671,(R (R Z4903 u8 8) u72 72),Z671,Z671⟩,⟨Z1507,Z6833,Z1507,Z1507⟩,(R Z2487 u108 108),Z3539⟩,⟨⟨(R Z802 u8 8),(R Z5491 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1646,Z7028,Z1646,Z1646⟩,Z2804,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z6214,Z1038,Z1038⟩,⟨Z2214,Z7455,Z2214,Z2214⟩,(R u121 Z3137 121)⟩,⟨⟨Z506,(R (R (R Z4806 u8 8) u22 22) u72 72),Z506,Z506⟩,⟨Z1357,Z6570,Z1357,Z1357⟩,⟨Z2414,Z7707,Z2414,Z2414⟩,(R u120 Z3307 120)⟩,⟨⟨(R u77 Z701 77),Z5026,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1537,Z6862,Z1537,Z1537⟩,(R Z2590 u98 98),Z3599⟩,⟨⟨(R Z828 u72 72),Z5790,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7131 u34 34) u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u120 (R u119 Z2892 119) 120),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4724,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1143 u85 85),Z6366,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2236 44),(R (R Z7522 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3196⟩,⟨⟨Z560,(R (R Z4832 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1392 91),Z6670,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2439,(R (R Z7759 u34 34) u98 98),Z2439,Z2439⟩,Z3375⟩,⟨⟨Z717,Z5199,Z717,Z717⟩,⟨(R u27 Z1558 27),Z6940,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u36 Z2655 36),Z3696⟩,⟨⟨Z920,(R (R Z5990 u34 34) u98 98),Z920,Z920⟩,⟨(R u37 Z1885 37),(R (R Z7192 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2935 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z6066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R (R Z7254 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z326,(R (R Z4759 u8 8) u72 72),Z326,Z326⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z6470,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2342,(R Z7602 u85 85),Z2342,Z2342⟩,(R u119 Z3257 119)⟩,⟨⟨(R u77 Z647 77),(R (R Z4876 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1469,Z6790,Z1469,Z1469⟩,⟨Z2469,Z7808,Z2469,Z2469⟩,Z3473⟩,⟨⟨Z770,(R Z5441 u22 22),Z770,Z770⟩,⟨Z1622,Z7003,Z1622,Z1622⟩,(R u119 (R u101 Z2740 101) 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z6138,Z1025,Z1025⟩,⟨Z2150,Z7435,Z2150,Z2150⟩,(R Z3099 u108 108)⟩,⟨⟨Z478,(R (R Z4790 u8 8) u72 72),Z478,Z478⟩,⟨Z1329,(R (R Z6540 u34 34) u98 98),Z1329,Z1329⟩,⟨Z2379,(R (R Z7688 u34 34) u98 98),Z2379,Z2379⟩,Z3293⟩,⟨⟨Z685,Z4912,Z685,Z685⟩,⟨Z1516,(R (R Z6843 u34 34) u98 98),Z1516,Z1516⟩,Z2537,Z3551⟩,⟨⟨Z807,Z5601,Z807,Z807⟩,⟨Z1654,Z7045,Z1654,Z1654⟩,(R u120 (R u119 Z2837 119) 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1063 u22 22),(R Z6298 u85 85),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2221 u108 108),Z7460,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z510,(R (R (R Z4812 u8 8) u22 22) u72 72),Z510,Z510⟩,⟨(R u91 Z1379 91),Z6588,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,(R (R Z7737 u34 34) u98 98),Z2421,Z2421⟩,Z3313⟩,⟨⟨(R u77 Z705 77),Z5082,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1541,Z6893,Z1541,Z1541⟩,Z2594,Z3614⟩,⟨⟨(R u65 Z859 65),Z5801,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u36 Z1825 36),(R (R Z7136 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u120 Z2897 120),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4735 u8 8) u72 72),Z247,Z247⟩,⟨Z1148,Z6390,Z1148,Z1148⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7527 u34 34) u98 98),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3203⟩,⟨⟨(R u44 Z580 44),(R (R Z4840 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1397 27),Z6706,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,(R (R Z7765 u34 34) u98 98),Z2443,Z2443⟩,Z3382⟩,⟨⟨Z733,Z5278,Z733,Z733⟩,⟨(R u27 Z1566 27),(R Z6960 u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2662,Z3745⟩,⟨⟨Z924,Z5998,Z924,Z924⟩,⟨(R u101 Z1892 101),Z7199,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121),(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4440,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z6086,Z985,Z985⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7266,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4765 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u120 Z1245 120),(R (R Z6496 u34 34) u98 98),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2351 u38 38),(R Z7624 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3267⟩,⟨⟨(R u77 Z654 77),(R (R Z4887 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1483 77),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2476,Z7816,Z2476,Z2476⟩,Z3496⟩,⟨⟨Z787,(R Z5457 u22 22),Z787,Z787⟩,⟨Z1627,Z7008,Z1627,Z1627⟩,(R (R Z2778 u22 22) u38 38),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z6154,Z1029,Z1029⟩,⟨(R Z2166 u108 108),(R (R Z7444 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z485,(R (R Z4796 u8 8) u72 72),Z485,Z485⟩,⟨Z1347,(R (R Z6552 u34 34) u98 98),Z1347,Z1347⟩,⟨Z2388,(R (R Z7693 u34 34) u98 98),Z2388,Z2388⟩,(R u120 Z3299 120)⟩,⟨⟨Z689,(R Z4955 u22 22),Z689,Z689⟩,⟨(R Z1526 u22 22),Z6848,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R Z2565 u34 34),Z3568⟩,⟨⟨Z815,Z5673,Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7085 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u119 Z2847 119),Z3885⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨Z1132,Z6318,Z1132,Z1132⟩,⟨(R u44 Z2227 44),Z7467,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3172⟩,⟨⟨(R u91 Z541 91),(R (R Z4819 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z6606,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),(R (R Z7743 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3339⟩,⟨⟨Z709,(R Z5100 u22 22),Z709,Z709⟩,⟨Z1546,Z6908,Z1546,Z1546⟩,(R u119 Z2627 119),Z3620⟩,⟨⟨Z883,Z5954,Z883,Z883⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7141,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u120 Z2905 120),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4740 u8 8) u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1173 u55 55),(R Z6414 u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2276,Z7536,Z2276,Z2276⟩,Z3207⟩,⟨⟨Z596,(R (R Z4847 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1421 91),Z6723,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z7773,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3388⟩,⟨⟨(R u77 Z753 77),(R Z5321 u22 22),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1585 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 Z2680 120),Z3750⟩,⟨⟨Z932,Z6016,Z932,Z932⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R (R Z7217 u34 34) u85 85) u98 98),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,(R u121 Z2945 121),Z4288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25271 ok25271)
