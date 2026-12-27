import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s22240 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035935128356700206) (lf 286725) (lf 286725)) (node (lf 810742502202319010) (lf 12013142084) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6375989263) (lf 999895880608383024) (lf 6375989263) (lf 6375989263)) (lf 2023655)) (node (node (lf 3288604685) (lf 6641602569237720039448) (lf 3288604685) (lf 3288604685)) (node (lf 1450033) (lf 738667310071709708) (lf 1450033) (lf 1450033)) (lf 14698569883) (lf 141304359002337)) (node (node (lf 12416458905) (lf 8486367059599694495788) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 891790796243107854) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3547567)) (node (node (lf 105014166282395) (lf 1112485874513608718) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 8707755000186771390490) (lf 1630403) (lf 1630403)) (lf 1067481769849749676) (lf 1008913529116033048))) (node (node (node (lf 2483200005) (lf 954870335869190202) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 129754385449040) (lf 11342766245) (lf 11342766245)) (node (lf 64327672045637) (lf 140746078945348) (lf 64327672045637) (lf 64327672045637)) (lf 9372081034554964132026)) (node (node (lf 29139004497941) (lf 7379472334386467536924) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 891789697402585100) (lf 1466419) (lf 1466419)) (lf 139103053766813) (lf 3227907)) (node (node (lf 981886983952629915) (lf 9298167918430513791028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362510381) (lf 8707863079980758712334) (lf 4362510381) (lf 4362510381)) (lf 7449927751) (lf 3342667)) (node (node (lf 2214846489) (lf 1112511163684077588) (lf 2214846489) (lf 2214846489)) (node (lf 8486466154191170060422) (lf 7305703374689027883040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8657952849) (lf 1008913529384468508))) (node (node (node (lf 11275534470) (lf 963880284506996808) (lf 11275534470) (lf 11275534470)) (node (lf 1417261) (lf 140754065293422) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 120953661784144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204256988)) (node (node (lf 954862087250813074) (lf 9298023790048298139676) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 5903624714399380570126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 105785658228184424664121374) (lf 3227925)) (node (node (lf 51129505521685) (lf 1112467182681440268) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341871) (lf 8707601874500905631764) (lf 8523341871) (lf 8523341871)) (lf 6912811049) (lf 3490145)) (node (node (lf 106113677893785) (lf 135800424005664) (lf 106113677893785) (lf 106113677893785)) (node (lf 1679555) (lf 1062937480238071840) (lf 1679555) (lf 1679555)) (lf 2056437) (lf 1144021518340046878))) (node (node (node (lf 2080497671) (lf 1117015865977405536) (lf 2080497671) (lf 2080497671)) (node (lf 130304007577765) (lf 8707529812508821061644) (lf 130304007577765) (lf 130304007577765)) (lf 1008923978503880856) (lf 70927023808609)) (node (node (lf 7895918115861830975622) (lf 9298023791147809767454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 8117288046444081840142) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 12987084341976450596896) (lf 3227941)) (node (node (lf 121506840682637) (lf 135799081926668) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268019740704) (lf 9445795896623801139220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846266603) (lf 3506553)) (node (node (lf 1351717) (lf 1062947929356861476) (lf 1351717) (lf 1351717)) (node (lf 7315497029) (lf 999889283538616356) (lf 7315497029) (lf 7315497029)) (lf 8389566549) (lf 878304193461829676)))) (node (node (node (node (lf 286739) (lf 878304193998700596) (lf 286739) (lf 286739)) (node (lf 1026919682631073957) (lf 7382532147) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14966972559) (lf 8707854091473201627184) (lf 14966972559) (lf 14966972559)) (lf 17249018101)) (node (node (lf 1204243) (lf 8412580072309605793816) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 792710504794947596) (lf 401453) (lf 401453)) (lf 68725987057749) (lf 141304358772929)) (node (node (lf 1269787) (lf 9298167914032467279916) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1062927584633323534) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7852564549) (lf 3260741)) (node (node (lf 105014166282383) (lf 98415820800014) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943860034904130) (lf 84669777969178) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 8523735143) (lf 1135014318682636312))) (node (node (node (lf 4764852231) (lf 1116999922454822970) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 16576790608) (lf 12416524453) (lf 12416524453)) (node (lf 121510330785941) (lf 1153051255569743940) (lf 121510330785941) (lf 121510330785941)) (lf 8389501021)) (node (node (lf 83417800140907063963435012) (lf 9371720694350722990108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417811) (lf 999876089399083020) (lf 417811) (lf 417811)) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 18143888236565) (lf 9298167925027583557696) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389042221) (lf 6493947549655459119124) (lf 8389042221) (lf 8389042221)) (lf 1108012517094375590) (lf 3424599)) (node (node (lf 6509830175) (lf 98416223698964) (lf 6509830175) (lf 6509830175)) (node (lf 4899528773) (lf 792721502729797664) (lf 4899528773) (lf 4899528773)) (lf 893009) (lf 1135014318951071772))) (node (node (node (lf 13423149208) (lf 1117002671837872200) (lf 13423149208) (lf 13423149208)) (node (lf 7315267629) (lf 639588117464072204) (lf 7315267629) (lf 7315267629)) (node (lf 16711868617) (lf 129749754937424) (lf 16711868617) (lf 16711868617)) (lf 115457138711704186634616894)) (node (node (lf 2080579607) (lf 9298113862040845713436) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 8707529813608332689422) (lf 1515699) (lf 1515699)) (lf 9371954918371161194654) (lf 3375385)) (node (node (lf 1946329101) (lf 806232303625043980) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 8707655917696434176020) (lf 17114341567) (lf 17114341567)) (lf 8121000009) (lf 3244397)) (node (node (lf 864779649745649816) (lf 1112510064977739808) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1794255) (lf 8707854082677108604960) (lf 1794255) (lf 1794255)) (lf 2056439) (lf 878304193193394216))) (node (node (node (lf 113811198828687) (lf 1117018065000661092) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 693631313797922828) (lf 1433647) (lf 1433647)) (lf 1117015867118911640) (lf 70927023611969)) (node (node (lf 1261038683667218452) (lf 8412616109902717845544) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639541) (lf 738668408778031118) (lf 8120639541) (lf 8120639541)) (lf 17248821471) (lf 3391797)) (node (node (lf 990879889489084556) (lf 1112511163147206668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 8117288053041151606810) (lf 106115288670369) (lf 106115288670369)) (lf 1941613) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 891811144321777712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315496973) (lf 8707854084876131860516) (lf 7315496973) (lf 7315496973)) (lf 16980549861) (lf 1026927928967725100)))) (node (node (node (node (lf 1597575) (lf 1008913530995081268) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 108863664291910) (lf 11745435815) (lf 11745435815)) (node (lf 794705) (lf 1062946276465541168) (lf 794705) (lf 794705)) (lf 8523849851)) (node (node (lf 1812127763) (lf 9298194924635115274264) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 8707655913298387664908) (lf 97318524526761) (lf 97318524526761)) (lf 105181121531399715726983244) (lf 141303956119745)) (node (node (lf 85232590831888008332066826) (lf 8264979113515059462196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559541) (lf 9445624756539425865742) (lf 4362559541) (lf 4362559541)) (lf 130307497681061) (lf 3211591)) (node (node (lf 105014032031887) (lf 98415821045774) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 6493992592248802672672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438291503) (lf 878296495806578716))) (node (node (node (lf 1630343) (lf 954870336271843392) (lf 1630343) (lf 1630343)) (node (lf 12550791341) (lf 120953661784115) (lf 12550791341) (lf 12550791341)) (node (lf 1098999269653364884) (lf 108859033780294) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719085)) (node (node (lf 99516071190675) (lf 8264952078723155656732) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 8707854071681992327180) (lf 1466515) (lf 1466515)) (lf 9298154428528259072156) (lf 3260685)) (node (node (lf 15944730714125) (lf 8486529204579442917448) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 6493974571253223391252) (lf 1564735) (lf 1564735)) (lf 8121016421) (lf 3277149)) (node (node (lf 6509830169) (lf 135800021450778) (lf 6509830169) (lf 6509830169)) (node (lf 647245) (lf 1062937480237973536) (lf 647245) (lf 647245)) (lf 7315529777) (lf 878300893987373086))) (node (node (node (lf 1155085) (lf 1026937276360065108) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 8707502790911056789516) (lf 7315234829) (lf 7315234829)) (node (lf 16711950549) (lf 1153043558988365918) (lf 16711950549) (lf 16711950549)) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 9298185919634883772444) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 8117261024846317568014) (lf 2023609) (lf 2023609)) (lf 53332690051153) (lf 3195163)) (node (node (lf 88521223397525) (lf 1112485874379390988) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819226783) (lf 891794095449096212) (lf 12819226783) (lf 12819226783)) (lf 991273) (lf 3359091)) (node (node (lf 1008911880453079192) (lf 87968312614944) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1925339) (lf 1153009474127904800) (lf 1925339) (lf 1925339)) (lf 2056371) (lf 1008913530189774888))) (node (node (node (lf 113261375897743) (lf 1135033563021803622) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879702695) (lf 720652910756888588) (lf 11879702695) (lf 11879702695)) (lf 6376087579) (lf 8658067553)) (node (node (lf 10268893333) (lf 9150611973642008690728) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 738668411596603406) (lf 3825541145) (lf 3825541145)) (lf 15101304993) (lf 3522875)) (node (node (lf 18144022454287) (lf 135799082172428) (lf 18144022454287) (lf 18144022454287)) (node (lf 869299194036617376) (lf 792718201376342042) (lf 869299194036617376) (lf 869299194036617376)) (lf 68726792478765) (lf 3441023)) (node (node (lf 95119098552483) (lf 990888681219186736) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695823) (lf 990888681219326000) (lf 1695823) (lf 1695823)) (lf 16443547829) (lf 1135014320024813612)))) (node (node (node (node (lf 106663500726406) (lf 1135014320561684532) (lf 106663500726406) (lf 106663500726406)) (node (lf 15503581351) (lf 120952453726259) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 120952453726276) (lf 14430134419) (lf 14430134419)) (lf 16980599019)) (node (node (lf 10403111059) (lf 7822176177757792567324) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409704) (lf 990868890010025996) (lf 97318457409704) (lf 97318457409704)) (lf 105181121531399715324264476) (lf 1157564758855778496)) (node (node (lf 102815008776339) (lf 8412616116499787612212) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959857197) (lf 78072708202510) (lf 3959857197) (lf 3959857197)) (lf 134155788370084) (lf 3195211)) (node (node (lf 8191210140627843104910) (lf 806241100255068180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98530627489893313900199942) (lf 8191093047033168429088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449976881) (lf 878307490923020316))) (node (node (node (lf 11342651527) (lf 1035935129564659776) (lf 11342651527) (lf 11342651527)) (node (lf 128654538801314) (lf 129754385465452) (lf 128654538801314) (lf 128654538801314)) (node (lf 14967038163) (lf 999907976310145094) (lf 14967038163) (lf 14967038163)) (lf 1153060609606975724)) (node (node (lf 117110136316053) (lf 9297996768450533867548) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1062926485256241164) (lf 101716973625493) (lf 101716973625493)) (lf 53332690001951) (lf 3211535)) (node (node (lf 51129237069837) (lf 9372081032898448162936) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 8117288049742616723476) (lf 8523358271) (lf 8523358271)) (lf 843849) (lf 3211615)) (node (node (lf 88521357631641) (lf 792721498770374688) (lf 88521357631641) (lf 88521357631641)) (node (lf 876623) (lf 8117459193125526880288) (lf 876623) (lf 876623)) (lf 8657707057) (lf 1035935127282958366))) (node (node (node (lf 13691617421) (lf 1117010368419266646) (lf 13691617421) (lf 13691617421)) (node (lf 11611185293) (lf 5903624713299868942348) (lf 11611185293) (lf 11611185293)) (lf 15101141145) (lf 70927023841401)) (node (node (lf 14429642899) (lf 9372080982320913285148) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 6493974567954688507918) (lf 1564839) (lf 1564839)) (lf 70925010329633) (lf 3326235)) (node (node (lf 121506572230805) (lf 1112497969007476748) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362477601) (lf 81371243085844) (lf 4362477601) (lf 4362477601)) (lf 7449976939) (lf 3375481)) (node (node (lf 1351843) (lf 90165322604580) (lf 1351843) (lf 1351843)) (node (lf 6241787981) (lf 792723701753053220) (lf 6241787981) (lf 6241787981)) (lf 9224480056518695862450) (lf 1135014319756378152))) (node (node (node (lf 5435940877) (lf 1144052856904466556) (lf 5435940877) (lf 5435940877)) (node (lf 105015240155279) (lf 8707583855704349605900) (lf 105015240155279) (lf 105015240155279)) (lf 14832853147) (lf 8658034753)) (node (node (lf 101715631349909) (lf 8264952087519248678956) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 8117360104038119899150) (lf 12416622745) (lf 12416622745)) (lf 15772459235) (lf 3350935)) (node (node (lf 52228882915343) (lf 1112477078420455438) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933327044768) (lf 8707655920994969059354) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 110016824868412175078228012) (lf 878287699444989976)) (node (node (lf 99517413531813) (lf 1062947930162167856) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 8117459201921619902512) (lf 6375989319) (lf 6375989319)) (lf 974951) (lf 954870335063883822))))) (node (node (node (node (node (lf 155655) (lf 1116999921649516590) (lf 155655) (lf 155655)) (node (lf 1026915284316102818) (lf 16576544836) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7449731087) (lf 1062946276331094064) (lf 7449731087) (lf 7449731087)) (lf 2023639)) (node (node (lf 5436088333) (lf 8486276976612030644248) (lf 5436088333) (lf 5436088333)) (node (lf 3288719401) (lf 8707601870102859120652) (lf 3288719401) (lf 3288719401)) (lf 16846119067) (lf 141304359002305)) (node (node (lf 1319065) (lf 8412616112101741101100) (lf 1319065) (lf 1319065)) (node (lf 12416524441) (lf 78070694838286) (lf 12416524441) (lf 12416524441)) (lf 55531981545509) (lf 3178821)) (node (node (lf 122606352326811) (lf 98415820701710) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 990876586591518746) (lf 1728707) (lf 1728707)) (lf 1135037413930401964) (lf 1026927927625547800))) (node (node (node (lf 4630683653) (lf 1008913531397734458) (lf 4630683653) (lf 4630683653)) (node (lf 11879653543) (lf 135805524607056) (lf 11879653543) (lf 11879653543)) (node (lf 51132995510293) (lf 1062970465587003460) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 8707754992490189996044) (lf 434227) (lf 434227)) (lf 123709890928797) (lf 3260675)) (node (node (lf 981886983818403986) (lf 8265006138411358617658) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362510365) (lf 1062927584767868942) (lf 4362510365) (lf 4362510365)) (lf 6912794663) (lf 3539285)) (node (node (lf 35736342749209) (lf 1062947928283119636) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486466157489704943750) (lf 792721500716531744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657952817) (lf 1026927927893983260))) (node (node (node (lf 13423018118) (lf 1008916280780783688) (lf 13423018118) (lf 13423018118)) (node (lf 3288703013) (lf 5460875833932270125068) (lf 3288703013) (lf 3288703013)) (node (lf 15101255881) (lf 1153042459476590672) (lf 15101255881) (lf 15101255881)) (lf 2089087)) (node (node (lf 954862087519248530) (lf 9298059818845317169180) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098977826827436180) (lf 6493920524759159963662) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 140202833862815) (lf 3277077)) (node (node (lf 2214830093) (lf 806225706555179020) (lf 2214830093) (lf 2214830093)) (node (lf 12953575611) (lf 7305703368091958116372) (lf 12953575611) (lf 12953575611)) (lf 991333) (lf 3514795)) (node (node (lf 123705863938201) (lf 87966299349024) (lf 123705863938201) (lf 123705863938201)) (node (lf 1794253) (lf 87968312852512) (lf 1794253) (lf 1794253)) (lf 2007267) (lf 878296496611885096))) (node (node (node (lf 3154370575) (lf 1135030264486920288) (lf 3154370575) (lf 3154370575)) (node (lf 130304007577741) (lf 666609718046916620) (lf 130304007577741) (lf 130304007577741)) (lf 1117015867253227672) (lf 70927023808577)) (node (node (lf 1253401) (lf 8265042151815214858270) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8707583856803861233678) (lf 1515577) (lf 1515577)) (lf 12987084341976316379168) (lf 3309861)) (node (node (lf 121506572181645) (lf 990890333708189708) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 1153002877058138132) (lf 106115691323553) (lf 106115691323553)) (lf 1941739) (lf 3539321)) (node (node (lf 55528894341157) (lf 98417297440804) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947789) (lf 1062939679261327396) (lf 5167947789) (lf 5167947789)) (lf 16980582645) (lf 878307491996762156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307492533633076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 12013387844) (lf 3154452519) (lf 3154452519)) (node (lf 122059683840142) (lf 990888682427482160) (lf 122059683840142) (lf 122059683840142)) (lf 17249018041)) (node (node (lf 1543675923) (lf 9298023787849274884120) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 7305703363693911605260) (lf 4362477609) (lf 4362477609)) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 9371981911925203976236) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 1152999578522910734) (lf 12819325083) (lf 12819325083)) (lf 6778560549) (lf 3293509)) (node (node (lf 122606352326799) (lf 135799216144398) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926090784102505085681668) (lf 1153006175592775706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927727) (lf 1144021517937393688))) (node (node (node (lf 1171591) (lf 1135014320964337722) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 140746078945331) (lf 12416589993) (lf 12416589993)) (node (lf 16443482325) (lf 990900775847329862) (lf 16443482325) (lf 16443482325)) (lf 141304224768237)) (node (node (lf 83418980732527781374738436) (lf 6862999529118679597084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 1062926485121794060) (lf 1482931) (lf 1482931)) (lf 8265136760400524181660) (lf 3178765)) (node (node (lf 18143888236557) (lf 9298276011418640646208) (lf 18143888236557) (lf 18143888236557)) (node (lf 11658630516849915559964) (lf 693635711844433940) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 135255433986214) (lf 3178845)) (node (node (lf 53330676293663) (lf 792718200235491354) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416071) (lf 891800691847757856) (lf 5436416071) (lf 5436416071)) (lf 892977) (lf 1144021518205829148))) (node (node (node (lf 106507) (lf 1135017070347386952) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 7305550241306580729868) (lf 3020201997) (lf 3020201997)) (node (lf 14430052505) (lf 1153051255569743952) (lf 14430052505) (lf 14430052505)) (lf 115457138711701987074490430)) (node (node (lf 5838675991) (lf 9150593952646429409308) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 9445399576558056931342) (lf 1564857) (lf 1564857)) (lf 9371954918371161129118) (lf 3424537)) (node (node (lf 51129237020685) (lf 1112477078286237708) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 792714905660030996) (lf 12819325103) (lf 12819325103)) (lf 8120999977) (lf 3309933)) (node (node (lf 1008894837821505688) (lf 1112511164489383968) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1925327) (lf 990879886334459936) (lf 1925327) (lf 1925327)) (lf 2023651) (lf 878307491728326696))) (node (node (node (lf 95668115988614) (lf 1135032463510175844) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060943) (lf 8117261023746805940236) (lf 61026184060943) (lf 61026184060943)) (lf 1794139) (lf 8658067577)) (node (node (lf 1261038684137005078) (lf 8486403086197690269736) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543145) (lf 738668409583337486) (lf 4362543145) (lf 4362543145)) (lf 15101321377) (lf 3359031)) (node (node (lf 990878240020267148) (lf 1062947927746248716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 720660610156855322) (lf 141300197695665) (lf 141300197695665)) (lf 8389501035) (lf 3359103)) (node (node (lf 88255274414891845003001860) (lf 96762392371248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906611405) (lf 9445795905419894161444) (lf 15906611405) (lf 15906611405)) (lf 16980549845) (lf 1035935128222482476)))) (node (node (node (node (lf 1335443) (lf 1026927929504596020) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 135802974240838) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 9445795912016963928112) (lf 5839167571) (lf 5839167571)) (lf 8389615675)) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 792710507613519884) (lf 106114751783081) (lf 106114751783081)) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (node (lf 85232590957989897477251082) (lf 7822284277342989189172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559533) (lf 990869989521752078) (lf 4362559533) (lf 4362559533)) (lf 134706081079461) (lf 3227975)) (node (node (lf 122606218076303) (lf 135799216390158) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 738678304382681120) (lf 1630279) (lf 1630279)) (lf 909421) (lf 878297595318222876))) (node (node (node (lf 10134610055) (lf 963877535526600768) (lf 10134610055) (lf 10134610055)) (node (lf 15772016813) (lf 120958292443228) (lf 15772016813) (lf 15772016813)) (node (lf 1761367) (lf 1153030364848586822) (lf 1761367) (lf 1761367)) (lf 141304224719069)) (node (node (lf 99516339626131) (lf 9297969746852769595420) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 990868891218182156) (lf 1482805) (lf 1482805)) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 1946378261) (lf 9150611991234194735176) (lf 1946378261) (lf 1946378261)) (node (lf 4362592315) (lf 720657308803399700) (lf 4362592315) (lf 4362592315)) (lf 6913040457) (lf 3293533)) (node (node (lf 53330676293657) (lf 84669777731610) (lf 53330676293657) (lf 53330676293657)) (node (lf 745549) (lf 87968312754208) (lf 745549) (lf 745549)) (lf 1056849) (lf 878304192522305566))) (node (node (node (lf 81000834017453136196747268) (lf 1035944475614822484) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686309) (lf 639588120282644492) (lf 11879686309) (lf 11879686309)) (node (lf 16711852233) (lf 1153051255569760364) (lf 16711852233) (lf 16711852233)) (lf 1153061708849987774)) (node (node (lf 10671562903) (lf 9150620974244193681436) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 8707556835206096961550) (lf 1564851) (lf 1564851)) (lf 70925010329693) (lf 3244315)) (node (node (lf 88521223397517) (lf 98415686483980) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325167) (lf 990873288056635412) (lf 17114325167) (lf 17114325167)) (lf 598057) (lf 3391859)) (node (node (lf 1008911880453062808) (lf 98417029005344) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1053962173398220994) (lf 792723699739787300) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1859795) (lf 1026927928699289640))) (node (node (node (lf 927837191354310790) (lf 1144040762276560998) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819243183) (lf 7305631306099873546252) (lf 12819243183) (lf 12819243183)) (lf 14967087323) (lf 8658067521)) (node (node (lf 10805780631) (lf 9150620980841263448104) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 792711604306575374) (lf 8120639513) (lf 8120639513)) (lf 141302345474209) (lf 3178813)) (node (node (lf 52229017165851) (lf 1153057303689166860) (lf 52229017165851) (lf 52229017165851)) (node (lf 1153027620231119024) (lf 7305703371390492999706) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8389501029) (lf 3473791)) (node (node (lf 99517145063587) (lf 990890336124108848) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436465223) (lf 1062946276330995760) (lf 5436465223) (lf 5436465223)) (lf 16443416757) (lf 878300895061114926)))) (node (node (node (node (lf 1409392645) (lf 1144021519816441908) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 120958292295760) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 122052099571780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980598971)) (node (node (lf 14161240211) (lf 8486258964412544385052) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 1062926485121695756) (lf 105564995961004) (lf 105564995961004)) (lf 123709890978005) (lf 1157563659344150720)) (node (node (lf 120409073901723) (lf 8265096207105371308084) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959857181) (lf 1152999578523009038) (lf 3959857181) (lf 3959857181)) (lf 1099008066820260004) (lf 3244363)) (node (node (lf 8191210140627843072142) (lf 81369229582356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 8707601881097975398432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1056879) (lf 900827138327379996))) (node (node (node (lf 13490135175) (lf 1116999922857476160) (lf 13490135175) (lf 13490135175)) (node (lf 128655344124076) (lf 135805524623468) (lf 128655344124076) (lf 128655344124076)) (node (lf 14967038151) (lf 9445795924111591833670) (lf 14967038151) (lf 14967038151)) (lf 1153060609606975708)) (node (node (lf 117110136348821) (lf 7379562406379015110684) (lf 117110136348821) (lf 117110136348821)) (node (lf 828761849185206420) (lf 9445795892225754628108) (lf 828761849185206420) (lf 828761849185206420)) (lf 69825498701855) (lf 3244303)) (node (node (lf 6241361947) (lf 135801497608240) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 8707583860102396117012) (lf 4228341791) (lf 4228341791)) (lf 843817) (lf 3277151)) (node (node (lf 106113677910173) (lf 806241101060374560) (lf 106113677910173) (lf 106113677910173)) (node (lf 876635) (lf 8707755003485306273824) (lf 876635) (lf 876635)) (lf 958515) (lf 1116999920575774750))) (node (node (node (lf 112161730035853) (lf 1135024766928781398) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906218149) (lf 6493920523659648335884) (lf 15906218149) (lf 15906218149)) (lf 16711950489) (lf 8658083965)) (node (node (lf 10671546503) (lf 6641602572536254922782) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 720654010268516366) (lf 1564823) (lf 1564823)) (lf 53332555735073) (lf 3522847)) (node (node (lf 121506572230797) (lf 76971183071244) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575985) (lf 1153002877057892372) (lf 8657575985) (lf 8657575985)) (lf 7449960547) (lf 3408249)) (node (node (lf 15235063971) (lf 98417297195044) (lf 15235063971) (lf 15235063971)) (node (lf 7315529805) (lf 90165322743844) (lf 7315529805) (lf 7315529805)) (lf 2007157) (lf 1144021519011135528))) (node (node (node (lf 3288604687) (lf 7084252369413516525592) (lf 3288604687) (lf 3288604687)) (node (lf 11745419407) (lf 720652913575460876) (lf 11745419407) (lf 11745419407)) (lf 14967070931) (lf 70926620958785)) (node (node (lf 10805780629) (lf 8486313016404165951532) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 8191147080333092323342) (lf 16711622837) (lf 16711622837)) (lf 15369789603) (lf 3375425)) (node (node (lf 86441664369572614550765582) (lf 738668407637180430) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1153027619828400288) (lf 792718204194914330) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 139104127590573) (lf 878296495538143256)) (node (node (lf 125905692598437) (lf 1112518862144634928) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731143) (lf 8707755012281399296048) (lf 7449731143) (lf 7449731143)) (lf 974935) (lf 963877534318641198))))) (node (node (node (node (node (lf 286727) (lf 1135014320159031342) (lf 286727) (lf 286727)) (node (lf 1026919682362613922) (lf 129754385449028) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14966972615) (lf 96764405874736) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 5436219405) (lf 7084360455804573614104) (lf 5436219405) (lf 5436219405)) (node (lf 4362477615) (lf 738667312084975628) (lf 4362477615) (lf 4362477615)) (lf 1810525) (lf 141304358969569)) (node (node (lf 12416458905) (lf 8486403088396713525292) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 990869989521653774) (lf 16711622825) (lf 16711622825)) (lf 7315693637) (lf 3195205)) (node (node (lf 88521357582479) (lf 1112497969141694478) (lf 88521357582479) (lf 88521357582479)) (node (lf 1859779) (lf 999883785980477466) (lf 1859779) (lf 1859779)) (lf 9298226494919463764140) (lf 1035935126880305176))) (node (node (node (lf 4630814725) (lf 1026927929907249210) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 7382630451) (lf 101716705222821) (lf 101716705222821)) (node (lf 12544308438262509879316) (lf 1062971565098647620) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889492573)) (node (node (lf 46732801155093) (lf 7895981168451274506268) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 9445624755439914237964) (lf 483379) (lf 483379)) (lf 139103322218653) (lf 3326211)) (node (node (lf 981886983952621714) (lf 9298167921729048674362) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389140533) (lf 9445795893325266255886) (lf 8389140533) (lf 8389140533)) (lf 135255434215622) (lf 3359063)) (node (node (lf 53328528793625) (lf 1112518860265586708) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 8117360113933724549152) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 1035935127148740636))) (node (node (node (lf 13423149190) (lf 1026930679290298440) (lf 13423149190) (lf 13423149190)) (node (lf 26941055082509) (lf 5903597691702104670220) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950551) (lf 1062971565098647632) (lf 16711950551) (lf 16711950551)) (lf 70927023726687)) (node (node (lf 954862087519273109) (lf 8486457122796149047324) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 466967) (lf 666610815545278478) (lf 466967) (lf 466967)) (lf 9371954918371161194702) (lf 3293461)) (node (node (lf 51129505521677) (lf 806229005090111500) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 792714903646765076) (lf 12953575599) (lf 12953575599)) (lf 827465) (lf 3539297)) (node (node (lf 123708011454621) (lf 98417028759584) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925325) (lf 1153009474127659040) (lf 1925325) (lf 1925325)) (lf 2007251) (lf 878297596123529256))) (node (node (node (lf 81605370723245044522893318) (lf 1144037463741677664) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130303739076749) (lf 5903651734897633214476) (lf 130303739076749) (lf 130303739076749)) (lf 1117010369560772760) (lf 8658083937)) (node (node (lf 1261025489527685140) (lf 9298113863140357341214) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362543157) (lf 720654013087088654) (lf 4362543157) (lf 4362543157)) (lf 15101321437) (lf 3440943)) (node (node (lf 720662262378037388) (lf 1112510063635562508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 6051252716781923729434) (lf 141300197744817) (lf 141300197744817)) (lf 1925347) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 98418102403120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315628109) (lf 90167336108068) (lf 7315628109) (lf 7315628109)) (lf 16712114405) (lf 900827139401121836)))) (node (node (node (node (lf 1204359) (lf 954870335466537012) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 16576790596) (lf 6912598055) (lf 6912598055)) (node (lf 6510223433) (lf 8707863098672456384560) (lf 6510223433) (lf 6510223433)) (lf 1153058410315284664)) (node (node (lf 1812111379) (lf 8486511163792654336024) (lf 1812111379) (lf 1812111379)) (node (lf 401449) (lf 792710505600253964) (lf 401449) (lf 401449)) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 32437673615379) (lf 9372080991117006307372) (lf 32437673615379) (lf 32437673615379)) (node (lf 16845856923) (lf 891790796914212878) (lf 16845856923) (lf 16845856923)) (lf 59930162274341) (lf 3342661)) (node (node (lf 122608365609119) (lf 1062947927880466446) (lf 122608365609119) (lf 122608365609119)) (node (lf 97926681079912863791333380) (lf 9445795899922336022554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523735087) (lf 878288799225069596))) (node (node (node (lf 1237127) (lf 1144021520219095098) (lf 1237127) (lf 1237127)) (node (lf 828759099802173604) (lf 140754065293392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832803989) (lf 999907975236288582) (lf 14832803989) (lf 14832803989)) (lf 141304224768221)) (node (node (lf 83418980840616371454885892) (lf 7084360458003596869660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1532083) (lf 76973196574732) (lf 1532083) (lf 1532083)) (lf 9298167940976811344028) (lf 3195149)) (node (node (lf 2214830107) (lf 9372062987713613070400) (lf 2214830107) (lf 2214830107)) (node (lf 11658900736126495326236) (lf 8117261028144852451348) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1108012517094375590) (lf 3195229)) (node (node (lf 4362346525) (lf 806241100657721370) (lf 4362346525) (lf 4362346525)) (node (lf 5436416069) (lf 87966299488288) (lf 5436416069) (lf 5436416069)) (lf 8657936465) (lf 878294296917508126))) (node (node (node (lf 122891) (lf 1144024269602144328) (lf 122891) (lf 122891)) (node (lf 7315234853) (lf 639588118269378572) (lf 7315234853) (lf 7315234853)) (node (lf 16711868569) (lf 140746079191120) (lf 16711868569) (lf 16711868569)) (lf 141304358985951)) (node (node (lf 5838725143) (lf 9298167905236374257692) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 6493947546356924235790) (lf 1515687) (lf 1515687)) (lf 9371954918370892693662) (lf 3522841)) (node (node (lf 6241361941) (lf 806234502648332300) (lf 6241361941) (lf 6241361941)) (node (lf 12819325087) (lf 81369229721620) (lf 12819325087) (lf 12819325087)) (lf 6778593321) (lf 3285391)) (node (node (lf 8265006124671624773784) (lf 1062947929088426016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1794243) (lf 1062937480372518944) (lf 1794243) (lf 1794243)) (lf 2023635) (lf 954870334661230632))) (node (node (node (lf 113260302033030) (lf 1144039662764933220) (lf 113260302033030) (lf 113260302033030)) (node (lf 11142112670088899641358) (lf 6051252709085342334988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 6376104027) (lf 70926889590881)) (node (node (lf 1261038684137005076) (lf 9150485872852442087464) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4362543129) (lf 8191093037137563779086) (lf 4362543129) (lf 4362543129)) (lf 141302345490593) (lf 3424567)) (node (node (lf 990879889489035404) (lf 76973196337164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197695649) (lf 738675006653104154) (lf 141300197695649) (lf 141300197695649)) (lf 68726792478821) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 98418102501424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832738445) (lf 891809487940780080) (lf 14832738445) (lf 14832738445)) (lf 16980549813) (lf 1116999921515298860)))) (node (node (node (node (lf 1597587) (lf 1035935128759353396) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 108863664537670) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 1153018270220927024) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 10403094675) (lf 6641539521041959993372) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 891789696731480076) (lf 106114751766697) (lf 106114751766697)) (lf 105181121531399715726917660) (lf 1157564759124410560)) (node (node (lf 85232590957988797898440714) (lf 8265006135112823734324) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362559517) (lf 999877188910710798) (lf 4362559517) (lf 4362559517)) (lf 134156258156770) (lf 3342663)) (node (node (lf 8191075032088930599054) (lf 1153057303823384590) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 56630687899719) (lf 7305649331493499338784) (lf 56630687899719) (lf 56630687899719)) (lf 8657952877) (lf 878300893853155356))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 12550774947) (lf 122057804071006) (lf 12550774947) (lf 12550774947)) (node (lf 12618104422856248672278) (lf 8707854103567829532742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 9371756723147742019612) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 8707863078881247084556) (lf 3557072917) (lf 3557072917)) (lf 1826911) (lf 3326221)) (node (node (lf 51129237069845) (lf 9150620998433449492552) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592303) (lf 7305631310497920057364) (lf 4362592303) (lf 4362592303)) (lf 6913040425) (lf 3342685)) (node (node (lf 6510092321) (lf 98416626352154) (lf 6510092321) (lf 6510092321)) (node (lf 647235) (lf 1153009474127560736) (lf 647235) (lf 647235)) (lf 1056817) (lf 878307491057238046))) (node (node (node (lf 11544002701) (lf 1135023667417153620) (lf 11544002701) (lf 11544002701)) (node (lf 11879686285) (lf 9445372553860781031436) (lf 11879686285) (lf 11879686285)) (lf 14295834777) (lf 1148555360443547838)) (node (node (lf 14429659287) (lf 9298275991627431346204) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 9445426598155821203470) (lf 1466535) (lf 1466535)) (lf 53332690051105) (lf 3277083)) (node (node (lf 121506840682651) (lf 135799081828364) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 999880487445594132) (lf 17114325151) (lf 17114325151)) (lf 8120770601) (lf 3539315)) (node (node (lf 1335331) (lf 792723697793630244) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 8117360116132747804708) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 1035935127954047016))) (node (node (node (lf 2214715405) (lf 1135043458626453624) (lf 2214715405) (lf 2214715405)) (node (lf 11879702671) (lf 720652911562194956) (lf 11879702671) (lf 11879702671)) (lf 14832853203) (lf 70926889394241)) (node (node (lf 1253527) (lf 7084333445201925619756) (lf 1253527) (lf 1253527)) (node (lf 12953526453) (lf 7305703364793423233038) (lf 12953526453) (lf 12953526453)) (lf 17248821409) (lf 3309885)) (node (node (lf 52229017165839) (lf 720654009127665678) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231119008) (lf 792718202181648410) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7315693613) (lf 3506559)) (node (node (lf 99517413499043) (lf 999895880608145456) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 96764405776432) (lf 6376005711) (lf 6376005711)) (lf 991351) (lf 878304193596047406)))) (node (node (node (node (lf 2483134469) (lf 878307492936286266) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 135804450734160) (lf 3288670245) (lf 3288670245)) (node (lf 1744981) (lf 129749620490308) (lf 1744981) (lf 1744981)) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 9150341751067296202780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961000) (lf 76973196476428) (lf 105564995961000) (lf 105564995961000)) (lf 123709890977949) (lf 3162371)) (node (node (lf 837756402579759250) (lf 8412670159695316156468) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389091381) (lf 8707854072781503954958) (lf 8389091381) (lf 8389091381)) (lf 134156258156708) (lf 3260747)) (node (node (lf 8191210140077751713934) (lf 98416223453204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7896134315035445444742) (lf 738678307201253408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 909393) (lf 954870333855924252))) (node (node (node (lf 13490266247) (lf 1135014321366990912) (lf 13490266247) (lf 13490266247)) (node (lf 128655344107682) (lf 1153051258992459884) (lf 128655344107682) (lf 128655344107682)) (node (lf 14967038103) (lf 999920069864292432) (lf 14967038103) (lf 14967038103)) (lf 1153060609606910172)) (node (node (lf 810733705035423890) (lf 7822284264148849655836) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1098979476296319140) (lf 1152998479011627020) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825364418591) (lf 3260687)) (node (node (lf 18143888187405) (lf 16576544819) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341883) (lf 720657311621971988) (lf 8523341883) (lf 8523341883)) (lf 8121016393) (lf 3318163)) (node (node (lf 106113677910169) (lf 1112485875721568288) (lf 106113677910169) (lf 106113677910169)) (node (lf 99740291233317385855844362) (lf 990879885126402080) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 111830139851395718072385586) (lf 1134993975838007326))) (node (node (node (lf 112161730035853) (lf 1144031966183538774) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906218125) (lf 666609716033650700) (lf 15906218125) (lf 15906218125)) (lf 16711753881) (lf 70927023841377)) (node (node (lf 14429708439) (lf 8412490003615593103390) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 7305631307199385174030) (lf 2023615) (lf 2023615)) (lf 70925010313249) (lf 3326241)) (node (node (lf 88521223348365) (lf 98415686582284) (lf 88521223348365) (lf 88521223348365)) (node (lf 8657575969) (lf 8707854076080038838292) (lf 8657575969) (lf 8657575969)) (lf 8255299691) (lf 3424633)) (node (node (lf 1368227) (lf 90167940087844) (lf 1368227) (lf 1368227)) (node (lf 5436448781) (lf 891802891542118436) (lf 5436448781) (lf 5436448781)) (lf 8121131093) (lf 810742495423397932))) (node (node (node (lf 5436088335) (lf 6641539518842936737816) (lf 5436088335) (lf 5436088335)) (node (lf 12819226767) (lf 9445453618654073847820) (lf 12819226767) (lf 12819226767)) (lf 16846151899) (lf 8657838145)) (node (node (lf 12416393365) (lf 9371756731943835041836) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 8707655914397899292686) (lf 12953526441) (lf 12953526441)) (lf 15504007331) (lf 3440961)) (node (node (lf 88521357615255) (lf 792711603165724686) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 84667764604954) (lf 565315) (lf 565315)) (lf 1135037413930598604) (lf 878300893584719896)) (node (node (lf 125906229469349) (lf 96764405637168) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181903) (lf 891809490625151024) (lf 5302181903) (lf 5302181903)) (lf 2040055) (lf 1008913530592428078))))) (node (node (node (node (node (lf 548871) (lf 1144021519413788718) (lf 548871) (lf 548871)) (node (lf 1026919682631049378) (lf 135805524607044) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893165199) (lf 1153018270220681264) (lf 13893165199) (lf 13893165199)) (lf 13872528070710259515448)) (node (node (lf 5436219425) (lf 7822284261949826400280) (lf 5436219425) (lf 5436219425)) (node (lf 401455) (lf 9445471633052583362572) (lf 401455) (lf 401455)) (lf 51133398294557) (lf 141304358969537)) (node (node (lf 1515673) (lf 9150485875051465343020) (lf 1515673) (lf 1515673)) (node (lf 1531963) (lf 999877188910612494) (lf 1531963) (lf 1531963)) (lf 7315693605) (lf 3227973)) (node (node (lf 122606352326807) (lf 78070694699022) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042054213) (lf 1062934181703188506) (lf 55531042054213) (lf 55531042054213)) (lf 1135037413527748780) (lf 1116999920173121560))) (node (node (node (lf 1105927) (lf 1035935129162006586) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 12013387856) (lf 11879653541) (lf 11879653541)) (node (lf 14832804051) (lf 129749754937412) (lf 14832804051) (lf 14832804051)) (lf 8658067549)) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 990868890010124300) (lf 417827) (lf 417827)) (lf 139103053717661) (lf 3547567)) (node (node (lf 1286173) (lf 9298113881832055013440) (lf 1286173) (lf 1286173)) (node (lf 8389140525) (lf 1152999578523254798) (lf 8389140525) (lf 8389140525)) (lf 135255434215590) (lf 3408215)) (node (node (lf 4362346527) (lf 81371242848276) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453701) (lf 8707655924293503942688) (lf 44535120453701) (lf 44535120453701)) (lf 1056877) (lf 1116999920441557020))) (node (node (node (lf 109962438312070) (lf 1035937878545055816) (lf 109962438312070) (lf 109962438312070)) (node (lf 3288702989) (lf 6493893502061884063756) (lf 3288702989) (lf 3288702989)) (node (lf 15101255833) (lf 122053173428304) (lf 15101255833) (lf 15101255833)) (lf 115457138711704186634747966)) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 8117234003248553295886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8265145767599913156766) (lf 3326229)) (node (node (lf 6241394717) (lf 1112473779751305228) (lf 6241394717) (lf 6241394717)) (node (lf 12953575583) (lf 8117360107336654782484) (lf 12953575583) (lf 12953575583)) (lf 827433) (lf 3178861)) (node (node (lf 123708011454617) (lf 135800424103968) (lf 123708011454617) (lf 123708011454617)) (node (lf 1695939) (lf 8191345248612301635616) (lf 1695939) (lf 1695939)) (lf 2007219) (lf 878300894658461736))) (node (node (node (lf 96217938911367) (lf 1035953271707844708) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062946280693858444) (lf 6493947545257412608012) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1117015867253129368) (lf 8658083905)) (node (node (lf 10330428900450345598996) (lf 9298167906335885885470) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 9445453619753585475598) (lf 3825639449) (lf 3825639449)) (lf 123710025212065) (lf 3457327)) (node (node (lf 990879889489084564) (lf 999897532962947084) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197744801) (lf 720660608143589402) (lf 141300197744801) (lf 141300197744801)) (lf 2056427) (lf 3219847)) (node (node (lf 88255274414894044227608610) (lf 891809487940640816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6241755149) (lf 1153011673150914596) (lf 6241755149) (lf 6241755149)) (lf 16712114357) (lf 1008913530458210348)))) (node (node (node (node (lf 1335431) (lf 963877534721294388) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 108857020432435) (lf 11342766243) (lf 11342766243)) (node (lf 663625) (lf 999895881682239536) (lf 663625) (lf 663625)) (lf 2056315)) (node (node (lf 5570207763) (lf 9298167903037351002136) (lf 5570207763) (lf 5570207763)) (node (lf 532529) (lf 8117360102938608271372) (lf 532529) (lf 532529)) (lf 68725718556701) (lf 141304224555201)) (node (node (lf 85231410240267290920763402) (lf 7822257255745224917044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 8707754993589701623822) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 64328208785445) (lf 3162439)) (node (node (lf 87421577519247) (lf 1112518859862933518) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 1153006175593021466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438324327) (lf 878294296783290396))) (node (node (node (lf 1368199) (lf 900827140743299136) (lf 1368199) (lf 1368199)) (node (lf 11745468579) (lf 1062970470351863900) (lf 11745468579) (lf 11745468579)) (node (lf 134705007206549) (lf 1062958370958999622) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180253)) (node (node (lf 83418980840616371656237060) (lf 7822230220953321111580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466531) (lf 1152998479011381260) (lf 1466531) (lf 1466531)) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 51129505521691) (lf 9372081002112122585152) (lf 51129505521691) (lf 51129505521691)) (node (lf 11658900736126092673052) (lf 6051252713483388846100) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 843877) (lf 3244381)) (node (node (lf 4362346521) (lf 84667764465690) (lf 4362346521) (lf 4362346521)) (node (lf 1646791) (lf 999887084515262496) (lf 1646791) (lf 1646791)) (lf 8657936433) (lf 878297595452440606))) (node (node (node (lf 221195) (lf 1008922877850550356) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 8117206980551277395980) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101239497) (lf 1062970465721352284) (lf 15101239497) (lf 15101239497)) (lf 1153061709118619838)) (node (node (lf 5838659591) (lf 9371954881531346681884) (lf 5838659591) (lf 5838659591)) (node (lf 1515671) (lf 693632413309550606) (lf 1515671) (lf 1515671)) (lf 1843297) (lf 3162395)) (node (node (lf 6241361933) (lf 806241099718197260) (lf 6241361933) (lf 6241361933)) (node (lf 17114325179) (lf 81371242987540) (lf 17114325179) (lf 17114325179)) (lf 991305) (lf 3482023)) (node (node (lf 1008911880453079196) (lf 1112518861070893088) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1925315) (lf 9445795903220870905888) (lf 1925315) (lf 1925315)) (lf 2056419) (lf 963877533915988008))) (node (node (node (lf 113261375774854) (lf 1117019164512288870) (lf 113261375774854) (lf 113261375774854)) (node (lf 11142328850567662002214) (lf 6493974566855176880140) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6241869851) (lf 70926889590849)) (node (node (lf 10268893333) (lf 8486529186987256873000) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 8707601871202370748430) (lf 8120705081) (lf 8120705081)) (lf 17248821469) (lf 3391803)) (node (node (lf 1302559) (lf 98415686828044) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 8707601877799440515098) (lf 141300197630113) (lf 141300197630113)) (lf 59930565189677) (lf 3408255)) (node (node (lf 88255274414894044227608580) (lf 135801497845808) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15906480269) (lf 96762392510512) (lf 15906480269) (lf 15906480269)) (lf 16443547861) (lf 1135001672419401772)))) (node (node (node (node (lf 1597603) (lf 1116999922052169780) (lf 1597603) (lf 1597603)) (node (lf 11745419399) (lf 135802974486598) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 108857020432452) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 14161191059) (lf 7084306414808068325404) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544936) (lf 76971183210508) (lf 864788446912544936) (lf 864788446912544936)) (lf 105181121517887267174711324) (lf 1157564759124213952)) (node (node (lf 102815008792731) (lf 8265042163909842763828) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389140539) (lf 1062927584633421838) (lf 8389140539) (lf 8389140539)) (lf 129757741858980) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 792714901700608020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848834) (lf 738678305187987488) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7449976913) (lf 878304192388087836))) (node (node (node (lf 13355901063) (lf 1026927930309902400) (lf 13355901063) (lf 13355901063)) (node (lf 102266259734690) (lf 129749754937395) (lf 102266259734690) (lf 102266259734690)) (node (lf 12618104419007622332438) (lf 8707863110767084290118) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139104664527069)) (node (node (lf 117108525703317) (lf 7084387479601361141788) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 999876090472939532) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 69825498701911) (lf 3162383)) (node (node (lf 1946378253) (lf 9150621013826612281444) (lf 1946378253) (lf 1946378253)) (node (lf 4362592287) (lf 720657309608706068) (lf 4362592287) (lf 4362592287)) (lf 991335) (lf 3162463)) (node (node (lf 87046201075363972919820312) (lf 1112479278651703328) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 745551) (lf 891800692518862880) (lf 745551) (lf 745551)) (lf 663601) (lf 1008913529518686238))) (node (node (node (lf 13691486349) (lf 1008923977362178134) (lf 13691486349) (lf 13691486349)) (node (lf 15906250925) (lf 5682263784414951669772) (lf 15906250925) (lf 15906250925)) (lf 16711950537) (lf 2105473)) (node (node (lf 10671546515) (lf 9372062967922403770396) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 6051252710184853962766) (lf 1466519) (lf 1466519)) (lf 53332689952801) (lf 3293467)) (node (node (lf 86322065875085) (lf 891811141905858572) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1062930883168305172) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3252619)) (node (node (lf 11208532131) (lf 806241101328810020) (lf 11208532131) (lf 11208532131)) (node (lf 5436448837) (lf 8707655926492527198244) (lf 5436448837) (lf 5436448837)) (lf 1728691) (lf 1116999921246863400))) (node (node (node (lf 3288457229) (lf 1144050657881211000) (lf 3288457229) (lf 3288457229)) (node (lf 97318524477583) (lf 8117288045344570212364) (lf 97318524477583) (lf 97318524477583)) (lf 16846135515) (lf 8658034785)) (node (node (lf 10805780629) (lf 7379508371979579588652) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 792711605111881742) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 3326269)) (node (node (lf 52231030448159) (lf 806232303759261710) (lf 52231030448159) (lf 52231030448159)) (node (lf 1153027620231053472) (lf 8117360110635189665818) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8389500973) (lf 3539327)) (node (node (lf 125906229436579) (lf 999897535378866224) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449747535) (lf 891809488611885104) (lf 7449747535) (lf 7449747535)) (lf 1040503) (lf 878307492130979886)))) (node (node (node (node (lf 4630618117) (lf 900827140340645946) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 122052099571763) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132995625029) (lf 7382630468) (lf 51132995625029) (lf 51132995625029)) (lf 16846119099)) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 105564995944616) (lf 1152998479011282956) (lf 105564995944616) (lf 105564995944616)) (lf 139103053766869) (lf 3195139)) (node (node (lf 981871590655615122) (lf 9298113875234985246772) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8389091357) (lf 9445723835731228196878) (lf 8389091357) (lf 8389091357)) (lf 1892455) (lf 3293515)) (node (node (lf 1318945) (lf 135799618797588) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 792721499911225376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909361) (lf 963877533110681628))) (node (node (node (lf 13490266265) (lf 1144021520621748288) (lf 13490266265) (lf 13490266265)) (node (lf 128655344124066) (lf 140749501890670) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430036119) (lf 1062970465587003472) (lf 14430036119) (lf 14430036119)) (lf 1139548161054703836)) (node (node (lf 954848893111279762) (lf 8486367050803601473564) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1098979476296319124) (lf 5682263785514463297550) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 2214830101) (lf 806222408020246540) (lf 2214830101) (lf 2214830101)) (node (lf 4228243487) (lf 738671708118220820) (lf 4228243487) (lf 4228243487)) (lf 8121016361) (lf 3440993)) (node (node (lf 123708011454623) (lf 98417028661280) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695949) (lf 999887084515360800) (lf 1695949) (lf 1695949)) (lf 2023669) (lf 1135014319085289502))) (node (node (node (lf 1171471) (lf 1035951072684589152) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 8117234002149041668108) (lf 97318390243469) (lf 97318390243469)) (lf 1117015867253227720) (lf 8658083961)) (node (node (lf 14429642887) (lf 9297933719155262193694) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 720654011073822734) (lf 1368215) (lf 1368215)) (lf 12987084341976450695200) (lf 3178789)) (node (node (lf 121506840682645) (lf 76973800554508) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862469153) (lf 1062930883302752276) (lf 70922862469153) (lf 70922862469153)) (lf 15906726115) (lf 3449251)) (node (node (lf 1859747) (lf 135800692539428) (lf 1859747) (lf 1859747)) (node (lf 6241755205) (lf 990882084149657636) (lf 6241755205) (lf 6241755205)) (lf 8121131061) (lf 878300894926897196))) (node (node (node (lf 5436219407) (lf 9297870665461944008728) (lf 5436219407) (lf 5436219407)) (node (lf 855780697969049742) (lf 6493992581253686394892) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967070875) (lf 141304359002361)) (node (node (lf 1253525) (lf 8265006130714777223212) (lf 1253525) (lf 1253525)) (node (lf 12953526425) (lf 792711607125147662) (lf 12953526425) (lf 12953526425)) (lf 8634112179769926238370) (lf 3522881)) (node (node (lf 88521357615247) (lf 806241099852414990) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 891797393983979546) (lf 581699) (lf 581699)) (lf 1135037413930598572) (lf 878307490654584856)) (node (node (lf 125906229502117) (lf 135801498091568) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 990888681219424304) (lf 7449862223) (lf 7449862223)) (lf 2089207) (lf 1026927929101942830))))))
set_option maxRecDepth 524288 in
private def p22240 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1922325c5f70c95191e2fb8646821f013c0874115809e0452089c04f02250e5e1bf839687370dfc1cd4111809e044215bc2a3056d0196026806487330dfc1cc40538096014a1fbc1511a3d0fce61c83f307ed1bc638086f08db71c0436d46cd8e021b32352c6f90d491bde37c86f68db31be436c46c78df21b1a35fc6f90d7d1c663b387188d3f1d9c34f46ef8ed21bba37ac73d0de91a863ab86a08e271d5c38946a38eca1a8a34ec7650d391c763b287368b7b1d542de43bd8e3a0ef238dc71b07791c6638c83bc8e2f1c7c1de46a38e2e0ef2005c6a300151a7e34f800a8d4b1a9400546a18d42002a34ec69d0015084e3008212991b17fc64646eb8c021baa63ac60118e931de3008c7687470e041d146558bfe1952327c5ff0c9d106e1c1841a8ca717fc329409d8562027215fc2ab057d31563008c548a5b180429645258c021492293c6010a4d14ae300852a87430e041d0439d87020e7227fc38509fd110630184409917096c6454d49806a101c3a6c27500dd1cee3a6873a9967012c098808d1966014a11ac013046a048a6a3c2531909351601880f7075e010a6a1c2b90179350610085f10dd133ee23b8cfa9a7f076400c4d3d8456088c0c08d3b82fa0b8269cc031075e329269bc10104560102698c0f714ca08ac111874b1a62072269ac3bf079212aa699c27705c134c63a5836305260b84019806a9a5f040c0e94d2581ee3492696c3691a4d34ae0b781ca9a4f00b46934d29844e333a693c02f05c1349605f800d0081016e12a805a9a4718a424a4d218bd218fa686c2f7017934260c782e099f711d42ec4c3998720fe46864cf799ee050c6844cf794ea04dc5b34ad18d2e33dc34c46d18ece1b422b2c56519f51ab63b386ac958f0e0c1e94abf958e04ec0a68abe958f2b1c0998ad098b30ab462c43b5906a20fc330883a8763008c1db83b50762108c24b838b0e631cc43a687089a3f05fc66d4b6984fa0b82535c0c102d529960158040861f0ab41a6830e825b29940a1812d028e29aa532cb69029e04ec5324b6994ee04dc5b4447d88fa11242624d1d855a0c3a68dc2b3018134662b385d89a2f040c0e84d1582ba03ec0e54d1384b234460ec823c9a1f053c61f4d0d87f6311a685c0ff018123860078202911723840d0888a9a1304b453446f38e861bca683ca4d01022b7a3afc2db06e11b063ab86c08e7f1d6c39f46cf8d9e1d9438147298ebe1ca2682c1d90409340e1c2856507a534062b385650bb1339e01580448dbb1be436e4c3999ce0fde1fb83f5187133fe5508077161933f623f812099f7077c11f4cf98b86173c31f4cf78bc618fa02ec25900b933d61c285d899e709646424cf183b20802674c15319d2015a677c02b00dd33b617f837099d7134c24a4ce98786047a673cc2d07fe30c2672c0f70085337e0ec8cde8d6b1be435a472d8ece1cb2671c21b00813386637849499bf09641004cdd8bd618e266dc0950c793366015806c82c30fb40b04cd787860efc66ac6030bfe1312669c3c504f6077411c46d58e9a1b52668c1d9047d333e0ec8202999b0d9c1b682e099970f04664c2b1055e0062663c3eb0ac60f4a3a5c18503120b82266c73d0e95132626683c9099119462ff834f0ca1331615580b505f20afa661c4f1095d330616782cb03391c8639083bc997f0d241b94cbd883a12a23b6c6fb0ed71db43b54cbb948e020c57b460d8bfa0c143064cb988e205e40884cb7838a0dda65ac6b90e0b1d9c3824cb3822232c63a186aa995f1ad437c870c995b03fc0214a5b95862d1403c8a5a8a532b6c03c8bac8427084c2944cab8bfa183264ac5fd192932a608181cc994f109c2ec4ca58206010a64fc0b909551c9664f8724994705345354ca185560bd42f682be993f1db43ac475d85ea0dca3adc75f0eb90b0e15582c28dd30aac17a82be83331ba43ad4195832a0b6c0cc4c9d8bda18ea37fc6170c751a9e35386fe9937040c0204c998bfa179437582cd0c191d462fe85e705f61832354c6a90ea216f264bcc8f0d911bae27b85288dd31da437446518c3a1942163c6a90dd60b1a365c6cb0ebe1bf264ac5e30c19324e2e882e09923040c02342bd85560af2160c2ab0581323e3b68724991b185c3274c8b8ac63212644c4f1190f03ec0af81d2990b076411c4c6381561b0e38486418e9a1b0a31ec479023d0aee15582ba8a3b19042e0863c8a2f17ac31f44fd866a0d841638c630df50856300821509fa149a1bdc5170b8614721bbc37b05960dda641c095023d05860b08056990317bc28a4c7f82ba015a1b5c36b06ca0b8263ec43b073909961328c7b87de016263cc7490e0f1d5c38346ed85b20dca0b1c3ed02c6015a372c2c70dca1d7c376439f87020e7a3a7c25f00b11b9e3a786e698ef084c2954c75843213dc2934c5b80da01bc022804301ba0d441818c5a98e7003c0204c718d6231be3a6873098db0df41f0850d004a0e32635c0f7017931a6012837d071a07b4633c70b0dc71cf43714753804a087428581e88e4f10d42de87270ed21d4a387c7650e1d3196007804498c71db43754c61844e011235bc7650d6d317e07982e08e871d9436746e18d5e1d5c37047418e861d0262ec4130869316e300821305c131661a7861d061d0cde19b81ab06c1315e2ff8c55843214b2137c58b041a09ba0f8c1f10031) (ReplayFast.packedGroup 6 0x1dc04289889d57257403f893e94932a5c03f8a489d53319c0f74ea78dc61acc0294ea58c063a8e2fe84629d43036400c4e9f9d3e2a44528807f15553a7e74f8c0300f22bf274fc0851d3b01dc58b4bd7848e092c5eb4e9b84862a0a74cc1dd04593a5e06b80189d2b12dc3244e9380520ff40324e9180ee2c0a476cc1b02f22c0a474c8e90a9e154c2a288f091d323a42a38551126523a6476854311d13a3e3828da69a5f0dbc69744b380520e6a256c4ad078612ca730c61b1cc13a36021804504223832745c64509813a261f68e0e9d0f055431e4e8580520e62741cd3f015a0c7424b4e818c52125a6bbc46f1aed39fe2b1823c9cfb1cc424b46f78dee1cd273dc4951cf31b6439a4e7784ea01aa07cc0f906d2074a73ac38b0e62124a739c0f706c60da46e98d27012636b2738c17f19b139be1eb838a9cdb010c02280d30ead161e1b784f51a5d098e1f782628aff15fc1e285869cd708441164e6981d61384366874486830d043234e6786863472732c1c506e936de01a8db69cc717b430d8d1d05960d2c64582bc9cc3045c18748eb9cc223b4475853111d13986730854b0a7e24c2730c9350a6a24ca675c46d19d538be1bf8e2e8d4b1a9438a4e5f8c3608f272ec3550ca9396e2778e489ca7054c7294e179c2e320a72cc4271caf10ac2b04e5582ae320a729c1830395375e0a88183190518662c385810c32375a728c409031601b2727c183039d39361b781d29c970dbc14f4e2f9a5a15647174e498c6a12a2723c46f0e3136460468d909c5717c47154e458c363472721c3a51959390607f8a649c7f319c0f440b3803202cc1034e3b84aa38ea71ecd89071938ee13a805900de0f1400782388e2f133438b4e39881201b271bc0250a1a0e4271ac00f008538ce0ec8dd29c6300c41d78cac9c5f1c4c38d4e2d82ae015a715c1ff057938a666c835119dd389e0b380568e6f0ebc39b4e1f87be387c1c54737880e00c439b4e2580620e041d786f89c470fb40ad80569c430f7c2118da71c3f1cc43784e1d80ca09a411d4e1b811a37fa70cc61d069e193a70bc34d0245369e0118da69c2b10240c98cd884c7098c02c4e1398de0ef2707c25500b134ce0158d330eae383a708c4e50951063e0c781910eae0b84707c0fd14c91d36015874c9c1b041c07a82e09c17038c0214e0987fe1a8a699c06d1a6601ba20dc41b0bb1381e2828dd99bb2014a363c6c70e69381608382be9c07076412d82029c0300ac6594b6984f62da2699c3511a6536360158c608de313546c641f783ee00622dec6f10b7937fe0b98471022137f627784a89a5b0fec6964d09832234223b2c0ff0ec937ee0ac87649bf302340554df7812a10b46fac0ff017d10e621c841a9a9707646a5442f87d618dc21784b09be708e411e82111be30d2c13f4def8c821ac26f6c6c10da51c7e0bc871e9bd70bf41164de984e208e26f3c10101ee09841138045001e372a6f2c095017a07cc00c4de3817a17cc05f4de18c360c3a6efc18b081233626eec42d0189376e27984ae872f0fec29083969bb332bc1c645618ac2375e2af85d89bab0fac2c04dd3817a02fc2f982bc9ba317c41614dcf811a04c43804dcd83be14626e5c2010406144c15f4dc98c6a160a6e3c5ed0b093716280838c9b0f0fec6c34dc3883a13c4255448389060c34091447788ee11e468e4dc18ac6095c11c4dbd87d6144c2888dbc9b7f18bc2ec4ac78c6e18bc67d8ac70bb135760bf8d5c9b7b33ec25784ab0c5e329a6ddc1311ae536e61f7825d00b1369e1ef8da68e6f0e7c39b839c9b6f101c0374db5806232926d9c423015536c61d48da89b5f00ac0dc8189030a36b63ab80409b570fac31a857c9b53142c1c64da788460e2a6d2c2f7057d128617b85f3057d1276250847308ee127432a86969b471a6c34c86170ca936861a7861d0ca9149e27b85269b3f19fc31d4d9d877e0f2c2c04d9b80da00cc1704d998c8202b26cbc6d50779365668e85010c3616126c9c2751915364623887210db204426c7c46f02293636236849298bf040462f4d8b84e60b826c3c50b0752361a6c2cd85071936263878702887f10fc0704d87871a14846c2c7030e1e0e6a6c1c34b1a3936061b784ed05360a7c139875701e6061c6af4d7f8bd618ea6bec293047135ee2398405198d35c66b88d769af3097c02a4d77811a04d40884d758c3e0c3a06dc0d701b600626b9c08d022115c62f784308adb108c01183e50da61d0c383872b1a9e15b424b456f8846008c1f285710ade125c3988d4e9ae31b3c6a74d6f801a010a6b6c031003135ae08180489ad3349c0204d6784b201526b2c25500a9358e09380549ac3054c02a4d5f86de07426aec1511905356e23687209ab3155c1348d469aaf11bc0894d55889e074a6a9c14b0036014a6a8c1510ec9353e21183909a9b03cc3ab4d4b84a6080a69fc46f011a0452696c5210735347e113829e997303dc659c227008131f60208c5d86c634b262dc0f7008130e608081d28ed311c438f4767879608e23b2c095017d1d5e111822b05c11d56203803500d91cf601883811a7d1cde0158c5a8e3f006c6594701809e32e237cc40518f90e2e1be838a871f0df41c7439186fa0e421c4c37d07110e361be838c86130a9418444358bf610d2324c5fb18b9181e2fa8606886f17ec21b45f78bee)) (q (ReplayFast.packedGroup 6 0xaa415380610da61a84014807913fa283a030c3e3003e0df403086ab00a601e44ca800b05520a94380810f02de287c03c8a1909ce090403c8077054224f44f5824b18fa276462e81d10076379a030c04d05520a9415387430d3a018408749fd80f2265400f83e3055227f450f80310e021b5435880530482092c63ec07900ee0a8449e89eb13b2089c0ec82011966080c63e85131c0927f615484cf09e6287c51584010e0205e423886d10e72130432284da932b01d403c89c2815301e405446d788f2055425740a99d16002c1508a19127a01dc4f58075138602a40988995135d02a603a89c300ee27ac0058a190062007c4fe89af0152373c7128a1e81530aa415382a30dae1b4c37186c10152038c659804913b2086c28581ea93fb24f4150899588f205540be84f1020627f44ca4dc382aa11e46e14eeb868a09fa6a2c5630b05002e00587090c8227446a28e8b80f2266a73dcce5138512fe23684be801735140058031003e0f8c03c899b1a9e01dc03a89eb1386040c659850b13b1002e03c801f009a266c507814b0052002a6a2c4db003e0df402682a9054e01d403c89c31a8a283c352c02907521a924e8c42313a135462698e8a8d87007c0a58da70d863bb24b6c13912d9320e00f82a70546142c12581ec946f05440c08edd06860732518c5f10a291be61c086f88393339407b81511a9a31740e44a2581ee35424b6c2a9054a363a26dc4db12d92826381838c93fb06041b181ce93a30aa4151801b029602b24d9c4e70955269e04a812319060d3407b817d1b59136e26d89fd00fe2892005c2a9054e0df477686410015136e5128eeb09b626cc4d38eef00a926ce0118a0889b73bac1318a3700b2015450483ed024e28c426d89a71dda19043848eb089b7049c1ed82a502ba055c4e889b309b618a42378e7b1a453bbe0ae807d13a13bb615482a3084602b266dc15919b531f60af80f718fa074a775ceeb13fa09544b6c96d00f22892775ceeb04ba28dc2d88a249dd701dc4b64e1188e63842710c1411c41353677580431a9a0112775c02f005a317c4cac757009125ce4b98079132932960158ca49dd33b94773c2751a213b960158c9a9dc711b424a4cf5870633d270dc1291c3537e60948df88d4b1a946964ee186fe11b41fc86a29baf11fc6eb4d758ac608e208dc11b1ae938fe71f838c9c1311b47044edf875634b2119c1bd04653b7604a811c9db710f426340b98be602e47024ec9867a3b2276cc0dd03393b5e17a8ed58bda0af2769c0b502c912962ef84a49da3089c101435386a6194a767c2ed0eee1a9c1b046cb8d960392766c6e103d93b2e30a85f69d93185425d85f69d8f0bec15f4ec585f6179c15e4ec38be602ec374471b8e0e1c6a65fc3010d0e32fa760c17f02a633a402b800d077e01b2048c09101920442196c35b065900d620380350eaa0e740b78433097d3afe17c82ba9d7b021c5d84237861608da75dc0291a593ae61e2823c9d1b0f3c00c4e5b8496014a592c255164939260078215073d13de27b85249c77038c26781d09a4711bc0b881129a2300ac11582230e9601aa196c627065907260c081c89a0b113c0244c3b800604420bec09902fa047a614c2f70575304e11081d704012f3e04980ef01812e3628985110bb12d8612d8d10964b01641df8e3a957711bc09781109237051c26a846d07ca348a48bce291d19221e1f1801f071522160ec823690f711cc421c3eb1cb51b161f58e4881db11cc66340cd819a1922072c0ed058a0392252c2e90c0d0ade00980c0814f246c05380a30142244a053c87b110a029c443423385fe0dd20ccc23307a5034631b8633164a03445b081631576210c5b0415b83320ada068cb2501c6034431b86330bda17a448b8abb07da05845e78c290046188c02b8059024e056c5c684a5056a09645f544a5811a090405486c50dea304c1ac84a498270cbc15a8d0517d52c9606885ed0c6e17ac3198c1316c203140b1815f15762f3c03a8a651649304e06886370c6617b42f585e90bc630a40118049074a3aec5e7816115763ae41f18ebd00a61aac357870f0e0e0e342788c4b1876142c0428b2517d638046094ebd8482092c1048bea9d7701040158b2500fa312a068c6370c6603441f68161179e01646258087094b095460940d18c6618dc55d86370c6630a431985eb0c6e17b40688ebb16c203140af84a49d7718cc2f586370bda034475c821b1d7a3aea61dc3a5075e118c61d84331d0b0ff47424ebd87c6007c12582b500a61acc371850b03dd3aee5f58227182602146254eb9824e05240628b60923721ec45680a51179034631b86330bda17ac2e280d11576245e75c8103179d210e07b84a59d722f3a068c16316c20fb40718623007200fc0b0805700b230a409384a502b62e34046884301a20272421c02304822f3c10d8843122e2fac15a80a90d8a1b8c37a81ef065e0e1c0da891a922f07c41c083a91875210e1208bcf122e0ad45f581f1044e210c1bb81b5105d245e48b80a9036a1b1437a832e9d73020c6254ae99d722ba42828aee9d73142c2838b089963045465880529d6f266415a89d695232f5c5484eb59a4e00624a0ceb5128201fc4b04eb580ee02144c54ead9d563ab2759c21d056a07ba758c3e10a0a0eb41c64eaf8c121a6a756c9ed12fe01e44a74eab9d56) (q (ReplayFast.packedGroup 6 0xf0402a813b19de019c117801901120444369870718da16645f24efd9dda3bee5a28ef98b322d6277bcbff0b32310277ac15d01793bce015806a9de3394471f8c029cd739445468e6b155539e67538e791aed3bbe1d28ca4991b013c238855919193bb60ae8d669d97369c3988ea69d6705740e94ea788de108c09a84929ca316dc2d48db08c3b01641df8ec1031613ac728800f00b20f0c1e284cb047a18746c144c98c0617fc2644e6f883a39ba646c71b18d91a0e3418c8c9d2f05fc7434e8b82aa072a63cc0b9057e17b42564101820225b24fec5fd08cd1d1676a80c48db70f841c6862598f215e219dc093003105ee1ad8bc48123369c3848c6f0c821c0c3a1842307c204d4046846f114a27f40558493092e024419d862502f6138436d87449cf715641fd86a29ccb15641fd87188e4f108420f87269c5313bc25746f78dee0cba6f7c15700a9333e12c8cce9b8718fc34a4cd39b86334c6eacc030b263012669c5ab1cc9332e015825903b2016466983bf078238a466c8cef0032035c6658def1baa01026a1c0fd1a8539ae2cc8aac9ccb370c71fc59f189138de2cb8ba89b8716a46e14d91809e36426f7c2110452332a6eac2f919bd332e17082591995026604c80189b9b116422a84a8911306d40d888889997332c02c4d998e120ad40468d989b87370c2db8ba69b5300946d44dc3810e36c62ce8c109b370f0402c4d7381de024c05f4d5d845208841704d3381a60b82658c70f1a5932a600c809316d129960ec811980de0f1c1e58409003208fc03580d702310ae611482b88e6f0e044e1873693ab0eb44ea4a2b825235ca508c3a91421286600480ac92371cac48d42b985720802266c4cd0af127d602784711b2e386a4f8c14108461bc24f5c4790241279e1a3837082330d3408c819693ab0ea455049d18286052459b49c3805633224dcc3c9077e12c422784ae935f050c0a78bbc935705b46cd8168933731c40294997828625d24c3c3c307a2160a4bec17f024125d60a7814916710fde1d783f69277014c657838a87ef040c1fb48a984f2062403543f787ee0122452cda70d9e35da449c0f714c91b0e6d38caf141d136e2b182570b0103c604980f101c10e8e1fb8db704f209dc3aa8407070200ac6d88a65199203f4699897b0c020e8a1fbc22b1b6e09e413b8755080e0e040158cc912f60e8c30082151c7d0ef61f5857d07a212a2196c3bf09b50aa6237846d170905f62388173022502a62b18275047500ce15882ad0245002e0058033130e021401980a90016095c4be403380660fac154808502fa38da154c0a904b60cb415480330152095c4ba8149026e265c1fb89aa865b095c4ea403380660214040832d138500ce1de803304ae02a21dec0a90553095c4dc42a78812064c03640a9801602a44c382a7001602a4042897c81531b0c1f58dcd015202140bec2a9054a0f8c00f82471bbe287c0be89af026e11c4658417d85520a8c1f1801f07ee266c6e18149015a37bc02940a9854e373436183eb05520a941f1801f009627ac6ef89f502fa26ac09b8471022a1b541de86b10c5e158c02980a9054307646c1417d9bbe27d4084815508f205fc31e8d5d02fa04843aa8cd9013605241e584411b420a8444988a5097a22a2150c93b054202a41868b8d1ba91b0e6e686c3010a0cb24b6c22900810cb615282a307c6007c50c814f048e014c35986ab0d5e1bd43a186c1065a0cac4b689d114560d5c4d7899b09ea05fc0a88ca88d873734153803393e227ac0a7893b05420f8c00f86c3135625b436986d50d821ac44e88053132e02a407b8c8b03b209ec13e8a65045200ca1dec3f506fa1b4c36a86d10e0e0ef439c85570b0a14041c683a5074e103401a89e68d8705fc3aa89e702120e9c3618cd9079235726e6cdcd010a38de04089c28ea70f8c00f82451d4e1d4a6e6c2a7137326e404189ea9b0708f46c182389abb26ac6ae899680e710240394d9b812a0492641c3bf07961612019c2e1190600cc04983c700310af62f882bc9a5317042e7851899071d2c6cd497b8c060374170497587c6007c1258ea719051a762b1823d0d4a3732153c00b1c6e261c0058e37010625d415482a707c6007c1be804b075a34a41c6870b0e061b8c34e8027190625ec1138cb303b2040407b8dca9a5314042858d2912f5242e322890a821f04c40874e3f80563a5c3ab4e378ac61d3413a8d93077e08e42c0858309f637de2f485189bcf03fc7004db181de29926c3c0251c7d35ee0108eb29ae3008c6b8471f88e21c7a6a9c0251b0d15b61dd856c8adf0eec2b74d23825e348a6a7c2f51cc934fe1828e6a98fb00946d84c698046353a119c347046512ce1fe84b296c30cf4765447b87c238da21cc47b0871283e1f38d5293fb04d469f46a58ac62d82350c5ed198918362f2860c89b70f2c2c140a9848e092c4ea400b801601e403b89ea8017095c03c800b003e0a84054822709b61a9450786a1135d265662e81d2815301e403a83e3054e0a8c26d899513b2092c50780310a1631a41d28e7b0151265600f86a586fa013415482a70d4924f61d48d2c8d431cf40ec86a1012a0b446e546a18ac61cf40ec8b610136080c1868b8c80c305646fb400b826e002c00f837d009a0aa4153807900c21b4c3508029143224f450783811af524f600f837d009a) (ReplayFast.packedGroup 6 0x5943618cdd1a6a2f22482c3e3003e3834482899700a61abc3838da9010626da4cbc1271a6a265a0dec02b00d606f414b47678e9a09d43b34005994a00124cecac91a39001613a8004920b0f8c00f8905133a04f402986af0e0e36a44ef89db1c1926764cf899d1c1924164e389c51c1900160028905005601bc1e58d8d1e162b8448380830496277a483c24b136d24166db8ce718ee00145748903805601bc1e58d8d04ae3c2c57089050b7e172c2fe8519120e14c44814005805632b403783cb00d636dc6c68ae9147e339c10d800504823c2c11d834d1cda288c04189ce800b0f8c5778cdd17362f345dd8d0f000a354a66ec3e3003e3372687c22f1735337609e80530d5e1c1c0418c939b522f8a577cb5701062cea574c27507520eb41d28db7142218745098593185e2b86015806b04ae02a41a68e6c9593172464949a787920efc69a8cdd095d2656092816a8853053c0a18ae0820310a404b80be807b00f40808a3f07c6007c03c899516ae05244d3499580f228fc77883e3003e265468789a780a61abc383838d1b5214046e149959446288475a498f96821b0c5f4403d947e04041f1801f007a1abc383838d0a023be4574403d962e263c4c680530106049c0a4814f026e2b8c5648b1d15a626540e48479007a269a080ce3b15de01e403a81011e1d38f671e8eba9a83089c0ec8d411df104061138241147e0f8c00f8bc103b23be41008c490a0217c41c682bf0e06040438780311d7630ba702c11702d52c3e1258be295df38ec1208a3f07c6007c1258aef03b23be41138b230a0208041c685f10e0638143878cb3004e00c46968b0e971f2e3c1c648999132231429f88c69d8300a46a94209844e23841048cb305663b02112c36f0535087e112821f05c108de13982369c77314471d40938126067271dce3b00f23c3e1258a3f17c538ee6288a3f04962bba055cda70e1231bc3208423114a0234753816f1c7602aa786c1d91b9532c61138cb09e0f01e403a8b369de301e403a8bc096bb053c5ae4e5f9cbe360a75ac15f1c0e32224d9c47302be26ca675c3e3003e266e0a7899b0c4e33aa739c3d10961381e07b8ef11ce537160ee823e9b873be45f14d0582a202f24cac0f70082265407b8d051a4903be0778d689963010462e829e98a3094c11384951df2076410082b90be214542e583850b9e13e46c18239012a09cc75a4b8f99621c0a51fc29d07c6007c12885a9147e050c7034b6380f22b92520cec501811c6e158871a947f164c5e1449585560abc100446780f22b5a232c2ab092911863828dc4853b118414e83a51e0e36dc0158ce5115201ac0c28a11020635ac3ab86030b7e17342fe846508ce13c42184a11875a284214ec46100563c1c035818519de0f2c4548569147e0dbc14e836f1e161d5c2fe8d2f09e6370a51fc46100563c1c035817f02de377c2d3801f07c614145208593071a28fc6288b8f0e0634442388743112636ec5b14a41945a165c5204dc38b7e17242ff8dc29e170ab4157823e9e13053c09b8b829e0f09d423046db8a1a1b6a657c3e3141e32bc63444058306101248ec42312393c1614a81d29e070e946b540af8e1219040574f018be2381277fc04b08e2365c6e74efd80620e8277bc2691d253b0607180ae88c3118477b80790b4e3b0277dc5011df307641298ed09def11842c985a7164d3bc662e8cb29dc7057c4fb4ec18b2631323a2c0fb02be10b43a289f69b6b094c11e44c782be3492230c251098e3b041d2836f003e0f8c7408505075a0ea427a81030092074c6af821b044608ac09380530d661aac35786e30e861c1c1c8841d08c236d45ee8a1103d225ec004818d030230b43808b7e9d83131c1d6859316313a061d28e6b844e35aa697c5fd0bfe1a62263c4c71cd634bc12780790b262f92697c4f5003e0f8c282838d0e1a1ad402981271a5d39ae2638e6b049e2bc6575859d15e139ae00f83e30ad2131c574838d0e1a1ad41b780530b5239ac279814f162539ae09381d301ee052456244c786de10ee1298d1e880b10ec20284c69ca314342bc4e3f8952329e2158ca69b63007c25484af083a049c49d4d19847e159468c4d7189aa3b8a486c14900a5019e033890d1ba9334e27a8696999705544f54c8d884611b474049f789e210b425641cd81f613c40af84ad039a3b5c062497d82aa11e44be490d8b56019c71f41db870a076c00c471b8556030230ec3a91861086610c852a88bf110422f456f88f204922b3c12b1bfd125e2b38238892b0bd417043b193ee26b43b4899880cf16a4033422f8a16361a033c0671b61062e3838da880cf0214033409188de35c2033c0671dde334a033c0671de2334c7358e511d8208bc5ba4067809e334c73580670eaa3bc41f08e5102c2024477b846f031604ec314859917ca31b43848c6f092e125421184cf1a2a2d620c5c3e106fa2f4c6028bf718da39ec38140918212013c6698e6b1de20f84728819f00be0ec4237813b0c5207646b3825902ba016430e8efb078a008c04888a51d96062c11e8d83097615bc6d0861b12190ec60b08a1d1995019e7788cd31ca205fc0338b7502fe08be2cc8b8883170df46d3814d07621c6a033ccd3031605bc77883e11cd639441be81611dee229477e806718022f4c60283ff1919019e237816f114a3be463f815d077e)))) (q (q (ReplayFast.packedGroup 6 0x5cc70d847104f1093e6cb8d76815317b41614005800a38040818005005609d45324005800a02a4506824f0152001450181030b2e172c503424f815200144e0824f164a2552127c0a9000a020c50140a9800a02a4505824e81db1024076424f800a02a41278b251539093e00280a9183e020c7748bb2815302a40158cc9078e1d3209ec17f00da0f2409240a9964a02a2095c3db07b2308a054c13d02560e8c00280a9182e13ec54a418f826e0462095c02b115203dc67288931a621d5c6888daf052603c422181d08233007472d40a9800a02a42ce8a96815304f4002802b04ea01ac08c81dd031e04ac3b383dd01523072095c13d005609d4035811903ba063c65680ff074a167409540a981fe00ac13a806b04ae0d34054412b805609d4035874d08120f2c0028bad17b6306c5be801d0256220c35580530482093c11d8c1d069b0d341d948838e861c3c4418dfe827b3ba409e476787d20f6c54b413d964a04f42ce8005152d04f609e80050ece04f40028bda827b092c09e48a78ed22dfa441c0031a5904f62ce813c89f7020c5d5413d9a92001454b8bad169a164c60e8c1704ea0014015806f0812306c0358521027a229c1f38c19000a102460d8257015213ec4418da1042a242c61048a782de0014290876916fa095c05484fb022e0854453488387960efc6e4476781062e4a362c149056a3b34029449d875a0ea45ee4005964a0012119c9a513460b820bec3ad075230ba002c00504662ab4002823302fa16a455c42779c4a2752119c17d000a06f62ce8593155505f6002817d093a08cc1318a8512e23804113826113b609dc0de4233893a05f4131800502063804119449d83c200ac0be88a9093a03dc36283b38e9a095c05484fb03be267c1d9449d82fa098c0028767093a25c44b78ee6893b05f408186c5000a098c01588a91bbe329424e81e88ecf00ac64d817c8dbf251c4a282e0893b0dbc24e44fb84ea37021f8c38507820f3c2c18df70b0105f60be874c83d316740f442798da21ce426041e98b362aba0bec1e9044e05f41208d9d065a17a428c84fb0ecd07a613a899702fb1d340f4802b1c82088c1f8827902f90fc60f48e41045603fc6f383cb005601ac12b8dc10152004c0ef899f069a241c1d9ce45190505f61e38cc9044e08ac148817c83d307a43a643918e0e0e420f4c1e904c6001420389d483d31d340f48263000a10241d9859d14ea29745548e21154d0ece53d8a631566388455b422f87ae0f7c55341e99b26098c002802b0e9a09d46a4856304ae370405483f1079210240358f0b03aa077410a834d02de240c012822f07660f5c53a8aad12c22a84554850b0a42383444180410362086c36f81e892072a14119c59d150108be13a8dc1042a240c015806b04ae02a40ea874d0812241408b89b9045e18d414b8233008124161a6819701a6010410d8d870a02320c3178d1c8dbf1b7c371871d0e1613041c78645083a210c557422f843608ba34bc5b3157911d675f804887ef36a42858ea8800b00141fb802b112608ac111869711522ba451f874d04ea0f1c0358cc9030a3444482859d14450fde34b802b000a22a45748a3f02060fdc12082750ece01ac15781851b5a109e511859d14750fde1fb80050206380434b8ae9147e0f8c00f898f1b521c3435a89b700a50fde0028103005622a41fb82410ece1d3413a801303ba0f2c0358e97008208ec0c2822b13390fde00284f102060fdc34b802b1152377c57483e30e9a09d41df83c9079601ac6d88f0b030a109c0e984a71dca00ac0358103115208ac1118d1112f63a8a213c3cb1e160efc278836906de06ec23a89a70856109c2e4861b1592077468c49db805622a4700849518bd26de0a48b5c920b28e451d82e08d8b00ac0bf8e768d2f001408185cb805622a413a856304ae01ac785823b030a05fc68e85c91b5911d6278836903763254255846308ea110226dc10309ea357a24ec4f503a6368c0b5849d08a61b1219dc137029e2cb20bec3c71b3a0cb42f485190b9613ec19d82e0821f13bc31a8696800b00145748a3f00561d3413a83bf079610240358d47120a09043b3823b002607740ef8307069a265c115803f021e267c26d890715c2020c1f18143170e324c62286cf02f9241e11d81171ba5136e13a824104760d346a38a3f120e136c57089b689b7136c5e0410f80562ba451f82750e9a0f2c204806b120a09043b381dd132e08ac6a383bf13b62bbc0418275048208ec183816f1a8e241c087859d1739043e1f18da90e061d0c587810f0b3a2cf2587c59d16d5241e78589071a112bbe120823b069a0c1c78583e3003e092c59f89df172e2f8409e8d0916da05f436987071b2a0e32570ce450b09043e046810e93b72c3c04189b78b3a2f324cbc241053124163a683cb04ea351c015806b077e00145748a3f07c6241410d822b044600fc08c81d503be265c4cf822f136e136c1f180831a1d26de13a8f0b1a8e2f8c4ef8257015216146848de0933f14642f885ef056d265e13a83cb1e16351c20483e3045e265c4cf8083165d267e0b7840907c6020c4db8b991a121da45b2499782de277c59f8be11a121da45b6490580562414020418b83161aba482c0051c8209d43a683cb1e16351c015806b15d228fc028845508b204640ee890503220d1c14b825715de) (q (ReplayFast.packedGroup 6 0xbe45778464919b2bbc17c834508cb0dc4479846481630d1410b8464813b0be4058809c9197198446c46599196233432c88ce965b09c40ee8e8d047d2bbe07f82f9057e17c477c8ebe94af0fb43a74a51824e0e8c19d493794a601f453d41d783ae080a255c3c1079a12aa25ec3c51ce5033625e80cc910b094c44248d3842a3bf244ec5fd0bfe1a4a44dc89d0aa214dc44d489d913a14ec46949358bfe0d242324933857e170c1d7852c91e716fc07d82be91e314bc2a28543126923be05a816c91d72aac03e8a5086770cec4758a570276297a475c13319450cee0a4833a8a6714cc475409d857e171404e453391de14cc2a6854911e523be477853d0a8223c2477c8ef0aaa24da498c9310a72153c49b4931926614dc49849c99392288607f8ebe93930d0c08182f906e2076412980ff144125964e4894b028e25924e4c14f02862722524caef149202147484aef95122fbc03c8af295d32adc570cbf50b2e2fba55bc5b10897166460f43e987ca0fa454c439f88960e7c2204a2185f20afc2f88ed0935b11b42688a208ad701246b78d0d1359124623684d107be108c6d387030e123b84637856b092128860a583dd00360e9c2118e74936710b44d9497b87c60e32240c56304b61a940ec85810b06144c2888e5f0c3633d42ec848107a502ae1ef80aa8c73186c731863891cf07e4510488f84b2344c1e280588eaf007c0a78dd88dcb084413f44c98be6081a136c6e504d902ae09a80aa895b18d425641ef820635ac115822303de06340c3897b13fa1d5a0f7c1030992074462e804283cf158c11d400183de00040f3487f8c3e360a0d0c87f03520684447487f91ce06c443f4ab392420c444944a9d87c231b436d87090776338236dc0250db5222e44581a7035e21fa4cec3e513392a5654a8b9b0a162ec254ac5050a0e2e4a4cec46d133a246a532ca65180d2a0e1a3837294cb167460a440589d611fc202438f9b120e3a098c08d004604c463188868317062c08c4a3d88460f7c011814d1ce928ee6d3870918de1904381874308460f7c011846f011a3a0a51cc563054117be09d80251b4e108c6cc45d38bde10c42e98c80945f0a4469f4a2185ee3b52502c2ab05ee0b824fbc3df1cf1269627a89a487230f8c1c845d187d617424f8c3df1d4d27a61ef8eca839b10b40e649e78376279a048c3df0121278604a8e1682570f5c095474d87ba1d324edc1d91b6903c601680f093a70f7c63449c5910627124e6c13d144127061fd8e2e937f0ea401e49bb81f63aca4d6c0491ade374c0fc80bc934b0db461c499d86fe39ea4c6c36f19a512ce35586af0e1e1c1c259852f0719260e132899692ff05746b2496b82ba35e24b3c15d00a9258e1e5857c86d700bc016836a92af076472f40ab804602aa4a7c14f023125360c1816a928b350468f4943996a3a4a49cc00d008924ae1288bd6923f0ea43614913868a0d440e849058cf22412487c65f0cce196c49549058ce624e21c8c01f0722014a3aac5050a162a0a38dc3ef131d1b7e1ef89f082b311e40ac84aa8ba318d46ed455f8c6a38a21facc8902be0fd476b89f689ff26ac67e4073805601ca24ac1d919510ec62af84fe85af01bc1a8806c81b3106406c809c85ab094c24a4233827a220c14e8982827b08cc16b8079027a0b544c6413d934a0b5c00f808507ae220c00289f90056377c09e89ad07ee25fc4eb818f0d5e1c1c2e88cd902de0ec4672899d074a39ba2e8c9a507ae001416b808513f20fdc4eb8883005604f44d6818f0d5e1c1c2038c7d13d10fde15686a487eb057c07d8ddc85af08cc16b893f11060abc15682ab056200ac6ef896707ea250c07b8ce50e3602f400c815f078e258c66c84d1089e06ec4088823062220d21fac88304660b5c49f8ddf12ce1b7c1fa802b027a25144d2808d02660fdc1d2840d074e255c3aa803502de1ce4368811087ef08cc4d2802305ae24fc002894f12d60f5c15686a5128e253412082b5043a0fda16bc23312d6017c16ac8c11d5908ce4d28883137601fc0b089b70ba2171c16a82d30592175c16b82ad055610c4485823313f228bc482842313c218fc15a891f121e189c18b8a3d06de244a4ddc90b134a26345928066936f05744be49a785560ac407b8d04934b28144d289e5010a242c4a949a584c600144a9898380f2260a4bec2ab056231aa4aac47f055a0ac44aa46df85aa0b4c16482d7055a11b4238896312fa1b7a4d1c2ab05623bd24cfc3ef18fd267607b871a932f0014033498f82a6015a4bfc241128d25560c181249293158c785413d855a0ac409e4947855e0ab473f4883928e220c04380851291251e4418281010e01fc4df897700ce242e2b182af055a097411e4883928e242c03e888300f2252413189cd0b2e274a4a3c0051105242e4418977010624fc131898d0b2e2642483c3a7007915be15682b10add241612f849491830abc15682571cfd1256113849491270abc15883811ad9220e4dd88830106224c4a748b791820c7445b48a981fe1c6a449c9e51b72019a441c97f00fa26ea3b3c0bf05f2030a3a6c3e707c6306231dc5f10bb1172e1b58da289f70e9c51f44f798ee13dc10a82028873186c31d43bd879212c2117c3e3045d0ece057838a87470be463c439187221aba1a6c09b087109e6277863507d60ef472c857c84eb) (ReplayFast.packedGroup 6 0x3924cccb4502be2ffa4c8c68d0bad25e62bd8d20866b0a1419a836092ef0bf414a837283830704676496f85fa0a541b8493f85ea0dc201dc03b0c0d24e66948e5c926b180c4fe435184220d42499c077159d1f9616782cb03350b5e12c81d905ae333a30cc61915c60f043f28991126624d23f2cad90c322b8c2cc8ae48ef70f3c00b8343068a08fa30ccadb07022b7449c877b0a02027456d83cf078225e44bb85810afa25541bb82610c311dee56f877b12f225dc4aa85b315cd1dee56d825d148a0f8c00f838d0e1a1ad456f809d079e0f341e080110b060904042805315b20a5402080451b9a10a212ec25d1b35027656f85b715b202743bd825707e11dee1e089911c1e291230cc50b15ad02860088044813b02740508ad904b2266452240a184c2097c4c88a44813b02744a98d9b148a24fc0508619053e2b62050c50115b60f8c00f838d0e1a1ad400a81fd044e2b6412387e50fbe014c01f81270ef602f40508ac08c33091c14587c2813b254c04e8a4504b2366a04ec96f0c320f3c1e08017013a09846e382068c3325bc4bb89790c32098404ecad9013a0d6c573461987820e0c30c409d92f225dc4aa825b013925be4c8896e9333021456f499195b624fc01e496f80e22b7a499cadb127e24ca4a9c38115ba0e144a98ae492ab18ac3188cf492a714942908838927f2b6c1c08add12730e9c56f493580b22912499ca3f04aa2912498c1dd04f635d248ec5ed057d0e7e046846f0846369c38187090e8619046378e8281ab03541cf41ef990a3a6411c411d89d607ba024c227023a319402482010be23312485c2731b8123ce72f85828c9f1a1c32748f199762b62477c07f15c50b5e6d28206832f0b5c0cb48d7961e2d9a466c5011b55224e01883af18c11cfe28083e3003e2e3a392c3e31aa5118638884611df11c860338070819b177406687250c0d175e1808caa86a30d4469941b38362103473440e783660ce433480e70bee1dac36442fb8bce3b1a160c5e705f60b0206fc0df1d4103a60658413014a10dc64b80e885ab15642018720855f095446e42338baa0abc156823304aa235a119c5d511820b5400282330bae17be466895c8baf273414e85d684672624119893e89230f8c76042d585aa28042cb813c85ab282c2ea82d51182273216ac4910baa289c44182d512aa0a744f189b512de224c4db8161142a26a451983a70bdd12462ea80050e7e289c5058991146a04f4026829d12de224c4db8161142a26a451983a709211cfe4418a268baf01d44e242758c8a09d22eac5d513ae0ab4447873e8bab1cfc0f085d50b8e242c4fc89e50a3614342eb888313d9175e4f281e10b8e175c1558161136e27cc4cc84311d6e247239fc9ed027a15a439f48e9921e2414497473f8e7e3ab246bceb91c1d23362d4813c913700a476f44bf89aa12fa3cdc95d0102271222fceab08be02144cb8a008e7f265c4f2445f932e254a05cc45f01711a3e03e8a468cdb19b452c8f07158119b63368a4300fa2972336cf0701062b1232ec62119e917161e085830a35170e22c80448b0b2c6c52a808315cd02be01189d3084602ba22fc45f137a02144e34549868e0d147794533810a307208ec227023912f60338e9e88cb019c5f9445f8102020c4f741d78442075a223c17913ed0be62008efe823b238402240b9929625440438960816b29dc553807d149d0176040805c813b0f041e7858480e3020c042807915b101760418bfe80730be4577803905b2040c1b8403b8e7e137a01cc2f9016a01c408e809d0076017457780b905f208b401c803f03fa07cc1de84470a921e9c00c44478f4600621dec79b003102e608e803b00ba01c417c80b9088e0af205cc071023a00ec02e88e911360be449983bd126a2bbc22c86930171111e0fe852711350ef607f8ca083eb16341a040b58bce02d2090c1f9045902e607d8376816b03fc15f405d83823b4a01dc11d013a2bbc05c812107da01740e086a1198a02d41bb85c50bce3afc2778e111bfa0f3401d801903ea016201dc0310076117a02ec12107da058c02e412195de04840818376847719b432e88d6824303fc17c811d0556119416e8ccd0242027475f82bf0b86179c2f8805d07820ef402a81f9008a00c411d43bd807600640fa805480bb017475f4121816a059a08ec465068e24d457789c9017204741e283d1024204940e086a1016a0ddc75f8dfd11de12f449c8459077904762328347119a272408e83c311e6049208ec93515de111c08e44bd83f20162223c0b51d7e33142f885e703820ddc1de845909de23bc02c81f911d10ef666285e70d421a4a11dc52d0a65047646689c908ca0d1c76e8cd11d7d01c6232834715de272417c812700e2071c1bb869104763b7408e8121057e111c00683c90b8617c422c839d0a5a23c4498423b85f202e44e48aef119a01c40e383770d1e08ec6b18a2105f238ac5778071038e0ddc34881f908b223a211dc127025a12f41de823b19a2099a1decdab1c560fac2c143a3877e0ef2038c0ff15de049c2328347119a27241d18071024e294408e812107a223ce009823e80e3015c1df83c300e204844798b29157e2d1c03f8b52968f2afc099807f17052ca65a3813316ed23ce4798abf00fe053409d8b2891e7053409d8b2a91b3053c09d8a66919f0efc1e184ca88cb))) (q (ReplayFast.packedGroup 6 0xf3c1e0838117321f5c14a8b0f0b0615dc0be42a3838603841bb42838cd621da11cc23908ae161411cc1c30602038406880e905060d241ba41c38142070c4058a15014203a470c883e83871d4405080d101d220fc0e185f115ae14c452f41c38bfe0aac67a883b15ae297c2988d2903fa14fc53e40e18142038406881c30ce220d20e1c0a101c208e42228833058e114441881c30efe104c2f0819f01a21d4440580a50c4e0a8a163c0e1014208e422888310bc21114419819f0f32123c22d87991062104c3bf80a305471b3421240e1847203a41e683c1054611440e284b1038a00540e380bf0782015c1e681bf023e17f4008833b0f560d2465f8445050203841198dac854708e407482a305a60d241a182c7105a179c18e881a85470a8c11c830106e50a8e15180d101d20a0c1b182390602004400a864f0ca60b8c5968ac885c70f341e382a5830e3b6a151c0d101d23864141c67110c909b619d879084730a94105c66b01a103260938015079a047c1e7801704720d0c3ae837312ee316417187db10361f043c5880704160a0c15180c900c60cfc13642a5814220ec06882a501d221dc06887a714862c2462c831f10510a960e28a4281d3034407482a4858f0f3c1e682dd06861972152c65f0cb621d2074c64301a20a941ab8451086e0b1c291881909020e04222845708b6216c4258789070e0b9c4358c9901d221c2163c45105560b1a291c65b01a110de32d885486af196c332886281d30e5407442c78bfa0f3c1e6801508b6179c67a86210686353c5ae42a5814230cc06840a181a202843218a4e81430d5c3318bb5054a028443a80d1105e0e141c082130a7a297a152cbb50cc621d417785f501a219bc1ab887915ae1164221844f14be1e2442d88550196104c0d780eb0d92323c21b8649096a148c328882b054a0ccc1634663976a0e04331860d19321f6429d88708cc72ed424080d110d6198c22b884b070e114442a4c338cb620f2339cbd70cca20fa331c6730cfa218a1dac66307692c261e6801502462c2408f4c158b5e08ca603c38514612d9e1c28b6697af19f433388648cf719f451f4669869e08fa331c66910ca198c43046698cf619a443b4bb58ce603425ccc21b01412e4e22b858588b616125c7c5f10a352dde06984c303352dae008804096cf179428a4b658cfa03425aec0bf05f502760d38063013928ee00b85e914752d1e414866b10552ca62b987e8961f19ac3f64b0989861942240c0d109022c3a54dca9b161201e460e45338a662a6a587c5a70b663072337c66f10ea19ec4314675851e1fda337c66f0cea2182577c61b19391dee3bd837295cf0e141c0852510dd1bb616686ec95b70e141c0883904261f2a56bc385070214923e9c3850702219c10987d2958321bc2a188668903120406885b50b662fba55fc13d14012af62ff861719e914c641d8531106d2a961928812953f06ec02b4a7d94fa1f62543c45d0081120614082330782034412b83f1150e0f1c2404a878b362832164c2c90b8e32aa52fca5f10e129f63e5866f0fad297e437866f107120be41788490cde212a521ca4310c219ac4314a5184ae160a4cac3cd002a06e44ca4a438ce219dc43a44dd89ba20d233cca430cce19e443b4a4f8cce19cc43c4a43907e197c41d4a3f8cf221824f8c9f10cd619cc3d381c5107527c63d48875038a19e441e41a593e237e40d28d768b0b0044021425d870a16143ea85470aa2219c12e886e8b0b0e1429b853b0a5e1f5c12e87d2856314dc29d87d684bb17941a840d184ba03442c282b0947717b41024585941616140028a65010e021453e4a0b80f201f453e42b184ba03445578bc5010201d453280050b0909761e0805904aa0ac412e80d1178a282c532806700f62c6a51ac5f3058528ce4058a15863a2072505cc2105630ac4505431993f21f8c18c880a93f30c4c18887de8563097414080d1010e2ed4033807f0c3104c600481e481a303440988a15153d04c64fc8a6501a200145858079184103464fc8a650782383c1c08131154a03441eb89f914ca004464d8005044e295454380291aa62af2098c0d113f2299400280790b3a2c9a068c0d116b627e45328a15155e0f8c1c08c330022001465c8b1b17ce00a46a98c4c81a327e45328a15155e0a746258a330466034431783e305622e2c1c083cd0782004427884a9083a28d40988db101c6092c6598be6946b0ea461940d1945a0f341e0838519ea03442788e3e8563312c51683cd078205541588cf501a210ac25842b1879a0ac2519c9f914ca2854557829d18960e0461982331886247c51683c1078e092c2408be694430ea44f64a1593f2282e53283c11c1d27f603b8b1a93f327e44fe85b7184127f61c083c10b6e2abc6198161131e015c63f83a918862e2c0938a3b16b527e604289f38b3e31324f6c133147527962f4851491730f8c6d840b5954e29dc05a8087000a2a3a2d6c5ad0b42304245bc8b706220c9445c49e382920462273c4e7190d275e0c18cfc85630fac3178cc2817712a405d84ae81370ac404d8b8c939300a449e49bd8b6629924bac9750286051c09f8a5e936f0ea471e49b587be39f44e946cb85da1b2c1b043518a32098428a430386060d424d4c07f008200ac522497592ea29640a68a768e47186c31f4099805a0262366c7230d9a) (q (ReplayFast.packedGroup 6 0x2ec04e80b507820bdc07a823100b208a43f183250fbd03d607a8a3285d3083404e8211016a37aa114c92b1d362a42106c09d042202d41e783c1041a07ec02c858304520bf4137c2e91d3d08a61e083cf041a07ec2c180590176038404e8211016a0de474f822904dd083605d80e105e60de41e783c10afa027410880b506621144182826f04191146070838507021a54221cc5703850de62fe85ff0d290cc61e0801700b2081c74f82f704dd0bce1e783c10afa027410880b505fa3bac174c067140e09be4e68011078e01b4033874b17e63af460e420d84b23a7a0e1c379158103260338ae917e502ee04e83850702315443880bb084a0bca05dc09d070a0e0462a8330813b070c137842506620f3c1e0826f084a15f4182809d038602d405d80c9041a21cc403845110d9083605a83cf013a070c1378425078215f418280bb019208342c68c110b523012106c8010ffe162422140bb879e0f042be80e9078e004403780b50d22083417487fd10021ffc2c4841101750836432820d100d09be04e80e904de1a52228c58b088715cc60843798a5e14dc434434180fa2ea2198c8710a5e21aa137c1c304de21c4179c53710e909be04e86930cae0f1c0e1801100de02d41798331068e0de413788730a6e21da137c1c304de1ee4143858d00c62bfa137c61106821dcc373828704dd0bce17e84f506e1027604e8017079e19a2085c07b00ee29d204ec1c3013a038408586890d0e0bcc1bcc8030a6e20021baca8d00ea2e8a179c1c305fa0ba61e3801100de02d41e08287041a217c2c58c0515fe01e403e806315262ea454f87b6841b0a1c1e683c10822301457b858b00c61ee44f384af0f4a12345ff410b813a038408583cf002e368411f410b819217fc1198385070619342ec84e91d5d03261438674813b0f1c008806f016a201406480a1013a083440282870386042c438420d882213d4431409d907a028432b8287016a0e0404e87bf05d22e8c20784111096218c2218685098600fc42d887503361e24065854305be083443586eb10e10ba60d781b50f122ddc43140c9900a0a1c1e3801100de02d417e80c90d12218c2088af700c61efc1b880b5079a0f040dd87a900ae12bc546814f17fd032617e8805050e0f1c008806f016a0f3c1e080d106f2032443a81c30c1a21c42be83750217162c60240c981a2201414386430c0a17d452181c5038e06fc4f88b090f7e0324031882b02162b32106c1af05e617e41068285066a13f437e85bb0eb611420adc2e902b6129206ec38307020374220445185e6181a222c27f086f0d2c35243418b220d02160c2c1035e06c441a42c18efe06d43c041f98782015c3ca81f904cd0a565f7850d18050a4657983a715ed028605080e1107903a607080e910f102d605a83cf07820e141c082130522089c14a845f10e10a561e783c1070a14dc2978480852302d411383cf078202d4212857d0522005c14a8d7d016a109414883cf078215f414a805907020e14109821b08a2001401e875510d63b1421b429587020e14109821b08a2111422e8453052a005452082c108b610dc435445b8a5e1414285878510a620540528b40886f2a9441b4425879e0f041c284250bca07ec21b4291800a02d41138381070a084c10d83cf07821144222803f08b614dc297848f084a114c2be829100b20d4454d429190a21e0c00a829114821ffc160858b102602945a7448f870a0f3c1e0848190ea21a41bd85190b0617c414a8817064a20ea22dc0b507020e141098227079e0f04438845b08bf2b041bd85190b0617c414a8815064a20e222dc0b507020e141098227043611442228871079e0f04212857d0fa615cc60e84570822217a228c5390a9e151443784250fa5111642385370a5e2124212884488270a546be435186a22ca43f843518aee15d4435425d80222a1c02242058022170c5b540f5864a0c5c40440bb8ae6312205ac0bb06a203841e683c100220014022804101ea117422c845501fe373434d87d10f9a00e420884890f8e2d4c19482b50f8602d45ef40bb879e0f0400b825d0176080c1008583180d02ee12e8005016b09841e0874f06a203840088381017602d43148445153502ee1e683c1070a005c2778413095e320410280bb1d860bec34d40b5816a2a6460c8079160902d60088045193602d41d2803c888b05f401e88eb193629e2209c3cd078237f212ec413079e0f0456b844506f609742c144458a76219a209c54b0a6a15341c28011070214944238a8710dd0d461c283810fb20d4443585350a4a21c21a8c41310ea0f3c1e083850bca0d4421bc5830a2910962f283850a31104e3ec8ad70a7e21c2171c02105c50fa64be8e068547053415143b3899e19ca1bac5b90b590dce22f823286af199c4824349803e25ea1a1c3e107d10cfe0fd8a2e863f178c4c8430186921a0a070c62301c10bfe1d484b285cf008c1d942e384961b12163c3df1ce90a8e1f28c8c8527094c6a04283875a187211cc37f1cc907264d381c88417090c6bd41c3870a0e0410940e184160a8c1e783c114a20f0470780e1074a120400881c3078e01bc01e80d10b4e166c55c41c384720344074828303860e141c08c5710de0a8c14982b081c308e40e180e101d20344008828306920b1c1bc82fd05fe011a163c239041621240e1848101a2) (ReplayFast.packedGroup 6 0x186c730872315a2074451d834f0442317a0fcc12102460344697804503f22554174c28f04650b6e02285e90bc617b44098543102d07e6147820d062203241208033024e0114008838101d229241a182d9082207e440842d9951a08a65fb8af7003e0bfc029420d8242048c0688d2f008a0f3c00b828f0466255411485ed041908a614781210246034469780450466255400b89f905b2178c5b38723040e08a43f042d9851e04840688d2f008a08cc4aa80170d322af42f4820705a608a42a187e884530c84114857510250b4e40b83210fd90ac605b84a50c0e1774406428d86720ccc41640a186c20a2c05040d580220f1c1c183cd0996035417786070eb21d8c3b586a705620a3419a8806851b0bbc19c84b7051a192c42985910ff10ac619a87fa851b12dc066864b0f7216443d7426d902e0926188882883c7078c02283cf002e0836391823c83c704843f18045002e17a42f68631106e202c10382291256078c1248a7e8247048409181b38cf609b441a41238cae048402285e30dfe07ea053c0a70246048402281b3157a07ee1d98bd7106906ce1198883138a286c1af84dc8247029c02283850706048c15681b28247048c11988830f35048e09080d11a5e00cc0538123041a05a40848045079e0e1400b8383157a1764307823f02420e141c081fb107e207419e83090dde1dbc323858918aa20e2106c121008a0e141c18011106a21842fe828f0466176430d882306220c4c40887e703f31a8447380408247029c09080450c0a056c0688123138a2af434c41b38c3602e42ec40dd896a037412e415b8c0a19dc1464123808a00cc09082c1016e181435083cf070a005c1c08657024606d4418880b035217743da8e61103a05b404f815b03c20c64133857b047e110c34c4123808a048416086a1106a20440d380e78f6e3984065c3111045031e41b880b02b607840f182670fc5029e01980450bda00542f580a39a1605b2019c121008a005401982c103a6028c32b80a70bb617ac2f485e30bda378c31889750ef21e743d187a70f2a02945998b3b0a1a056a053c20d024200cc16081d3138a011455e80a30cae0f341c28383002a029c3cc87790f560bb419c82b112aa1764391860f02461e5c46b80cb018e12d45b087750eee1d0435384e106c202141898311135207e43c840c791ae04843cc82ed07060e0406e84410f1a031c25d80e681970bb43d583cd078e13143cf80cb096e039e0738baf036627b45e342b1879a0f1c3018cd5139612dc3cf40a78146048401982c103a627140228965070a0e0c053420d8146048401982c103a62714022838507061e844b280a7841a1762051c12100660b040e989c5008a03440518835014e2af45eb40a78f4204840e980151bc625d2051cb6501a2048401981d3058201141c18015014e028c21880bd05562af43a883b481471dfc3cc8015017e20c424580a31671029e0908799008a00542f585ed1bc6029c418848b16710a360908a3f106909b633b883a816b17f42ff83b48067040c05a8015008a0f34241803302420e141c180b90bb217ac2f680c312ea1e643d081fb836a0a3c0fd425d906612dc41f40a181421f6a05ac10304ba00fc1d28121025a1e643d0878f051606d405a8b9f11ae27b407f8b3084bb048400b8011078e0054081812d0f321e841de80b9036a10344e28ba3050a042c3c989170c3108361e680150c3618b4091812c840b178c55e41fb88222e8a05bc0b70bd6071e1c184a7086104860e38121043607120e3c12104360972090c121038e195c1e7801708260bf43bd41c7808a071c18087da838f011409081c7040a1f420e3c661063e1f5a050c0a109761eb2090c04501a21a341c283810a4a04841b78365038a25bc11381c307e227920e2c381070a14940fd4121808a034434681c507020e1429280d1038601141c285e90a2a048428c857b0c560fdc4aa81c703ff25044c0895100f227ba0e3c3cf002e0f1c7388d82838b0e041c280450a4a1a341c181fb03860bf42f485150242146431580b9171a0b4c1b840b5851606d45d240a1896a12dc06e87ce813b2fdc2908c04808b02d4050809d00220114020825d041902ee0ff82f2816b02ec04e81c501760bd405a837105b600e40e341c580220104079803881d312f45f940e1803e376205dc0bb016a09b406880e101d2071452188190f522c2418d8c59168d09b605d809d038e07ec05d8385070214b416c809d016a00440228c9b19da083622c869a83f70ac43ea855110dd071e04e8b6a838b03440508cb7148504861c2851904ca145207ac28d051e1f2a05dc25d013b027405d820d02420ba407a81fb0ae6204c18e8231104906fe10981c281eb027407a834505fa048410680bb01c202d41e0805906a2109417b869301c20f3400a83710aee07140e381bf09e602f408f826c85ef0e141c082f681eb083405d80e1013a0e141c080f506a2109434a82f798ae15dc3f585370fd903d609080bb013a08c407a42e9841a15a405a82e904ce0dec1a842e98782016404e80b50462048405d82111bd603d2090c20d02420ba2179c385171d0ba61e7838506a207f42f885c482430bdc04e8211016a0482106c0bb079e0f04179857d05d20274070858306f20834694823101ea0e141c182ab0c750bce106809d042202d411682e9041a))))) (q (q (q (ReplayFast.packedGroup 6 0x129c02b8043079a0f1c66a85fd0c061214031803b064602844b4842d0292268201dc7a70f2a1eac3cf82ef0bbe12dc01d40a1903612dc407406390220c8c3d04043835a06d43d04015802e12ac0688033008a180c2fe85ff002a2044427886510ae218417280cd01cd005606885ff0c06010c0198017090a01140da801505de0ac43b087630e821a9c26f84e3081a018c42e8841067200fc0504063836a12dc25c884d0f8200fc73087db051a0a2c1b04015879a0f1c66a85ff0bfa0b74301801510ee216413684b71cc2391474389ca8087018c0218ea480c7011400b862d0c660e141c182e90bb1010e09082c1002e01143168385094e074c4e28d2f194d00ce02280170c5a18cc1c2838305561764168891d006610b47524033879a0f043508c9e802f011401983c1002e015c350805911ce2daa019c121006601141e0801700b2010c41f80631076185c4bc8543106d018e30b85e31b3d010e090803300c6207441a8045079a0f1c32180a703f6034405186310ee21dd43ad87410086131412e80b6814f190c090803300c620744058835008a0f341e3851d0cae028c3b887750eb61d0402184c504ba029c2e080b68087195c090803310160044252883b0892113402140b7824220d402283c1002e015c2088c3d018e071c05b8c7f05822efa063cc1b0cae048441a8831084613845aa80ff0581029e022851d0cae048431f85e3094a20ea051c615067a190c76485f701ba1ed2031c121106a01141e0801700b2015c1e783cd00220f1c30d8e61046225e403687b50fee20dc0d4806312a6054c62c883f099633cc6dc84bb160e2c842868aec8067028c40880cb0176034401980450782005c02b81210c36398456887b7034e029a05dc2e90149028e33e81b5008a034401980a30c2e18fc16d80a7062201141e0801700b2034430b89790cfe20a42a18824814f0f0400b805900ae0f3c62c8231051e38b40a98cf304aa2cc415a8b908147031c02280a3014e186c146860f036a032414782e5051a06d41c2838106c20c4437d882d0ed602ec32340c98efa03d41478ece818f011405180a70c360a3430781b5018e1df43f980f505da1db419a40c785ca0c44063876d105a07d43fa40c7866a1fcc18887f4814f0344019812115a1028e0688033014e028a019c2e90065029e02283c1002e015c05b80d1036a04841c283810c1e186c1468699014e0b94188828f105a0d8437d876b03ea191c3fa80bb8b12315441340a7836a203440d828f01921dc43bb87290d4e0d841628e95089a203a051c0450782005c02c8057079a00441e3863f12f2178c051881710ee0c444148e61046201b426587bb1006018c25d828504aa2bea051c0450bb6171c2df83c1002e015c05b81b505de181c3ac87630ed61a9c19a80a3051a0d8414580bb014e208205dc5c70b7e0c443e3881b0fe63b2418187b0814f0f341e387f50f922094416803f0606207c3d984cb081a0e1c25d8c1a81470bbc0da80450782005c02b80b70c0e1d8c353833500b20e141c08e61046203543d78213066e0a2c3e24017802e0a040908045079a08cc05280d10066028c568861b014e02ec41a88230622204418a80c70f4102ee20880ba818f26ac35081d0817700541e68045002e0a0411980a501a2048401980a315a2186c0538125078e004403680bb025a26ac3c680c7034e1e62063c381175a2edc4df8a74817704840e781d101f62652053c045002e0a0411980a501a2048401980a30d32178c053838515ae145441c852f106d029e00b80a3050208cc05280d1024200cc022838515a2186c34c85e3014e2b5c28a88270a5e2092053c31506220c4c00b80a3050208cc05280d1024200cc0228ad10c1e186c06381b5051a02ec3ca80a70efa0bb41b086fb0ed603d640d80c9870a0e040fa86470fe6162462a8814814f06e405340bb802e0a0411980a501a200cc02280c90d421e4447380bb0f1e151c3d140c9802e0a0411980a501a2048405186991d8a004465940c7808a0a0411980a501a2048434c883510460a34063831110220bec04f83150f421a843658780818f048441a8045058206b43d086a106222042051c0c9008a005c1408233157a17b405280d10066185c28b8015018e028c1408233014a136c06840c7808a005c1408233157a17b42f480a501a2048401986170a2e19fc00a80c3039e031a064c0450c2e0d540648654818f25d406340c9808a005c1408233157a17b42f480a501a200cc30b85170cfe005406480a3002a06e40c18a6a8193005406180c712ea060c19d40c78f4e150c3d140a781fe05b2052c121008a07ec10281b2806704840228d2f12a9005e090804500220f1c1c08033024e029c09180d11a5e07e441a8411002e15a44aa8233157e2574755828907c6007c029806d02fe1abc0b588a90e0e10745088886802f048c068812103f2029c019804506e6078c13382f3002e185c33f8abd12f2145c41d85db0bda20c440580c7013e02944ca877e802f005c1e7812301a204840fc8373106a078c13382f3047e104401981270d32032407a8211060a16ac13740c984820e0407480c917de0d0c16c41f9808a00cc10682410242048c0688d2f024e0e040fc82e912aa099c14780e906860bcc411841101922a341148bee85e7048409180d11a5e01144aa80a70066) (q (ReplayFast.packedGroup 6 0x2b3457c89ed15850a365a98b830ed230f2145c6b700c9042e0858374850b01dc600871f16e909be12583e30e3d09b60ec825b1cbe15fa133c13b14d109761f582c30be618dc258424998ce082a11ac149026e2caa114c09502a2374a109c095003108365a088a516dd062e6f68d7682f7062c0bd8ba2840b108c1d483df1cfa369a0fec5b318a507ee20580ec83f310b426341f78a1210841c441d784b6322c35281d71be107d61eb83d9153107c67478710835b16742db8a9282b30fac21681590359078e27a8e4c839b13bc25641c7811a04cc05641c582be0fa427341a7834e2c720e1c1531af106fe1318b5e8373119457e41b587de389a0d9c8e1193506be0ec80b4835b26cc0e68cc10e8902c6007802d016208020d3c0671845066631a889d04f1062e1ac835d14c9056e2a4896e825b0bd415d40f1887a03c205bc1470dee35c204cc243056a189c197404f809e391a01dc0b7007629cc04c800500f22b7204cc0b7007629cc0428ba08023004404c40db8022036a06fc01101bd048600881f6823f00444e141078022332207ac0111bc903b60088cc6819300441e940a3802207c200cc011003100ee05180ed007613ec064403b8ad200ea076c0b70146164c53d40a3816e028c53880c901d9028e05180f5023e056c113800504c201e45728121196603fc0838f0c82430e9c01388e11dbe140438887050691047e042859d175103d605180b714f2047c05b80f514f600145228a5900460e9c1eb84611135047e05b812081eb047c07a41238b3a29ea08fc0b7000a291411382611296220c53d85a1141603fc14f836b196503d605b894b1106039c06ac0110056076412d8c8b05721252051c0b7023e03d408f80a3016e0f5c1d3812d01aa0014091866c825b29b41eb8a7b000a3b04522411f816e03b405180b70242047c1d383d7010a2cc4091c24b029204b208fc085172102966148474814702dc05180f5014a028c08f812301a9056e002890682470e9c1eb8da90e1a1ad40c7806111ad047e05180b714da02dc53d80b7000a291401483d71aa5029605180b7014a03d653880c9800a14a2052c3a7016e029405180c901aa01e40028429031503560028466819302dc05280a3000a29140148a6d1aa629ea051c0b701ea028c091824101da0f5c090808502b62e42051c0f5016e048c064811f01ce03b405183d701aa056e03088d7026e04b628580e081ab158c1f580d514dd048e1d380ec81eb02dc06480a5023e03b41d38121010a03d45d2412194de169453d411f8496090c53740f58a161d5a076ca71010a2e7a073c07114de01fc52240c99722021453640b7816e2eac07682631776220c0648b950e9e35e412f804907da049c1d28bb9024202cc59a40c9816e03b40648e891771032605b80ed04c62eec6b28127081e047a05bc0ed110603d412a8d651c1e049c1f680b700920e9405980c901ce04842c98bb281cf164c59e40c98b262f2a059c1d91c1e0f1412a82631bde032405940b781ea02dc2cb8bb2816f03b470783ed1aca049c12a80b7074e04b46f78123023e2cbc6d387030e1e039a096c0ed016e383c1f683a71aca049c1ed8029009a235c091811f08de27045ce41238b2e2f2a090c62907b6108c0918da681eb03b474480ed016e098c5d883a71792095407a8def1676369c381870f11362f3207ac0ed016e098c5d88d6507ae273c014888302ce02cc5cd8d53179902de07680b704c603d4571411f8c520482076c0b701da047c076807f1c6d048e3848c6f08221262090c24d08222a72059c0111ace096444781d900b20ae41e28c851b060d2c2e085cf1a4e1454059411f80fe36e45d340f58b2e2b92076cdb915b216c457140e791362e7206ec47309ca397c65e40d58b4a16e42c1863517a103461d389e8819b1b1c05640cb8846124a064c5c91b05031e43f823c816f2c9405b856900ce2ba205dc01107da01642048473033233ba05bcdb9014502d62b188f2814f004407640a587b20f7453b40a380ce2ec2050c563047d018e3608a1880af0f444664045826a0e7a021c011012a047c4f0819b046a036a01dc03b0086021403b8bad00ce2b7a021c03b17461c845cf403b80ea020c0408af7132e2fba019c01b1219005e03c8af4802b0b3c3af4011802a00440688121008a0e141c085b50cf208cc55e81c50bd206fa00acb930029004600885370065004600b8015008a1a2c01d88170492005c00a80450d1600ec34088770066162414783c70a3e0e141c18011055a186c169823100de010c2ec85e90385010e1c0860313fe283450b8859072a095412b803d12e100ee00a80450d021a2c43b80330b12005c147865702420e141c182ab0bda00ec414861b0bb20b444ff843b1da900ee19c86150c8e1ddc353803b05d61f5c47383130fd900ce00a80450d1600cc573403b86c20c540d787a70d421e1a019c017008a0e142a1855115ae1f4c3ea85e90a2a14642bd81fd0fd60c8440a4017802a01143458121107614dc2a88ada802b011400b803b01a218b431980330242005441a8385070634bc20885d9140208cc140837300ce05844c4807b138900ee01980a5182a2732019c015002e048402283cf07820e141e3863501a2056c05a883b05922b1a00ac0bb002e01141e0838507060344319862d00660ba455e85d9002a) (ReplayFast.packedGroup 6 0x2fdc0308b45029214141d480e08653069c12e85a907c2019c1be8bff151a2bdc236814f003e094402986b505aa30120d3c1a7065216ac2998c1d02c23af2194c3370662019c0d3832906650cde2d88330866b3b8c21680fb19121a3423181cb06ce3b62198c0670b562c5c19885ab034e0ca60b084bc805b13cc643802d18b5069e2d581a70b6e30720d3c5ab0652069c03f8c3e8667021c47743298b6e019c2d58b1706520cc603d8bc0865316ac6258329066234e451189cd06660154051c10309ea26940e581d306ce349c6b480a301ae3572199c3df02ba054c5ab8b8702fa0112198c06717c634e458b83df185e00a46a98c488653019c2d58e9e85af360c2e085cf0a2a0b5a0d9c25903b2359c02c8153078a360c6f985c10b9e14540d9432585461cc46d340938452374c1b38092863f164c62042e5829a0b9218bc3c51be50c4e0188417082a234c00c41c1802a065a031c549038100be0a48062805b00bc0168ccc857f01dc58940df8026037a12ec25d057e16a460642bf84ba01fc2d88c2500ce2c82137c571099210c212ecc450b563002117c3e7057d04862808390820304041318121045e166c5568075000a2c62117c0390242166c5e142178e6e00ea090c5b90072195c10b822f000a0482117c5a1045e0d0457f422f8b42098c49b42178b4200e41178005042d08be01c808316c5085e0418ba883bf1abc3838c7c82b31bcc19540cb8296283c63880ca8073056401c41819b722a4a0acc0050203195c0904039845e16cc01c8c010b46311a01ccdb90626168c18986450b6608bc32b823317de2a344f78039042e158c0ac815508f2097407681810816194c0188317042603dc21781df0a3204020acc15904dd0c5e5e983251689097623c815517a6336c665825d168a38640a482b51169085e11785b30cae08cc01c8bd3151a2fbc10b8bfe862716cc11782c918090bd603c8a92845f36e411785b3062505662788158845f195c140823300720bd42d9822f062e166c18f432582aa11e415a814904ba22d218fc24b063e0ab40a483f516b10c7e285824b07c60e941418e311ad62d6410d831d856a278c3708000862f195c1408233007216cc2cd8be4845f16cc11742f58b660bd4189c59b15590bd62d98657050208cc01c82f517c230f460d850b029e092c1568caf07522d547188c2c85eb166c17a85b30cae0a0411980391882085c5f242f58b6607d432b8281046600e460c82bf17b50b666d0835303cd0afe00e824b1335085e1258cea82430b6410b403980720bd4352825b19160d2c372827f19e2380c166802f0be2048418f8095057d0bd617a82bb04c2251217ac2f5063a00e217bc2611a3d0bd601c851308721a92117c59b183d07d63a6822f03ea2a5a01cc03907d604162b1825b0b0500e6132810500721bb47758c8a85932ab4143c077163100e60828d3907e609841b483630afe140401c82870592313458d8aaf18421484014874d003e0ea46c242c9844e326c4b98d26850f04141b183690b66040c1138d690b3628a201cc36306d20b241138038820b096c08242178b3616d460241058afe04146d085130d39041668f810505ee299410b82cb050d085e68f810505ee299464d8287042e1112165c4370dc904162bf85131956041418b857f0a2632ac1658653059a18343a8827f0402003c0238457064a0c4c17a4327877e258a192c28714c900e601c8d6881970f7c065426d8ac609b20d7c25b035d0c8e1f580b4833313bc0cc40d5823e0352022c02300890a861e882a0862719c4189428f87c60a3a01bc037087d07de1ef81f6818f0f44063432187d6157a18fc5ed0c71069601181a4860b17ec39342d5809a0b5217ec0db033900fe1bb82fd007e0c1218ec6a515de0c0218dc03b176d076e0ed841a802f005c54540df8832037a18bc5d7062d037e06f8440863327f455742dd85ba172468e86a481e700c41d78c90807303cc01c8c1318bd0c5e306829e862b0dc4676896c8543187c15040d981b20062189c67d0cca24ba188c8b7115622cc18b88ac860b072c54181d2851f007c49d428994ca01fc0428a548477196411d88cb11a90a1e144828f050e23d2085c0e715662492073c0e7064a0c7449140e792220c5c48a40718216039c03880870d1d0c060ec825b040d07ce0f9801885ff0bfc553814d14b90bfe0a7814916a5099e7848267154d07d61ee81f485f7230c450832711750bde48788e906ae19ac49642f585ea0bdc490832112510bde194832712290bd647c8909064a23fa179cb4502662dd2124c50b04910bbe28582e885db05041744197832e01b2085c10b1a0e23c2124c24913a50ba61ef82e881df03bc17040cd828e009415a86df084603320f6c01d072207b420e8d1a85d701dc562426f97a62bdc5468c01168a09bc5ba42e993a61cc406542e5884626d2160c14b05810b8e134830703cd0b6e0a482c485b316dc4de42c98592284a169cd2704250b461688cff17ed0b461688a4b00fe2a2a168c085002d0b264ac807913090b1612582ac8583134c23682b08577089c0fc40f5812a28dc6a18d2701ea35a2158c42300460b1a04cc35b0131061e4ea8a9681e3061c0784063856a278c17180630d5d0ab628580e187c60382155c2ab15e504061f5815f0afa04046df413188460ad409880ac8557))) (q (ReplayFast.packedGroup 6 0xf7c06780f588963072067cd39019e16ac61740cf89da040c72980cf075201142d58b86819f16ac5ab4097820613b468a89a318fe375c078815d067206341df83c519ae074c4d28ccd1ad20844107823f18b23784733847d0d25002e02b80f50016299427680cf090a0fac239887b0c6a174420e86d713322a3400d83eb17de0f8c2b181af012d033e5f78a8d17fe38945fb801f07ce377c037cc0515ee01bc4db400b80ae002c55780f5019e11cc2e8815f14ba377c5268a9700462a5c43d841d155a257471281991542061c280838f1d75033e02b800b155e03d40fa84ed1bbe040c71280cf020b29345508029152e2ab44b0895d1aa62a0464581d904b60b2c48982b91ad1033e7128a971bbe0612005c0f500ae002c09380cf08e6174409240cf801604cc02b404b926604e415f400b81ea015c6ef800b0632377c43d841d048e3ab452481210331002e02b800b1c4a377c0518a488017091c02b809f01ea377c0828a4903ea38940258ddf096a0df400f800b00a61aac38782c902fe0afc23780cf0d4505fe20183fb1619033e2ad855d00ee033c586413384ce375c17f4125826e05245c58dd716b504164998dd705d5038628280e081eb375407a8aab0b262ab207ac0571bbe3a7402b8ddf0b260a1a06fc4d108da0e9c1584057812636e402b40d1803a091402940979b562f4c280802e80af34e402b406f8a02142c0eb8bd280af01bc53285b700ad01be02b809300de16dc2ce8bf480df01bc04b833701a2167454940d18ad204f40cc850109ea0fac31a86d71dc60f5c1a4870d0d6a16745a589e3035e2f6204bc569027a066428084f507d618d436b8ee307ae02144ea85a514c6008c1c6870b0dc6082c0d78a8480df06b42db806f01a2025c2ce8b4b135a303a037c5b700dd03462ce8bfc80df0cdc27a8079012e01bc2ce8c0e812f1674605406f803e040c268814f08da0b1c20e8ea50b3a2bfc06a82c517b1015e049805713e6299202bc097026613d41f586350dae3b8c0378a8d17ee0bcc1d4805704823512037c0f509ea0fac31a86d71dc622740818235048e015c1d28a1104f20344280802b07223c0c20e84a908d20f244c3833f00dd03461d482d080af18d41f588b900ae038204bc4f50206025c06f81f502d603445f78a9718362df45a682471a561da2068c16b0676072c0b7810501a22fdc5ff8b75168a0ea4022410593aa2a9c534804514b90346123828d01a230b44538b5081a3007c02986af0e0e0ea463e86c301c2034459f40df812e037c6008c1b155230b461e8b55048e247a06fc09702660bfc27a8103014605fc0158e7103a201ac77780df151a2fdc5ff8b4508da0814361862304820cb206fc3bf05fe037c5508aa714ba11b410282490c46041454040df8792091c14780e1083a14041938d9d0d1a08c423180df0249028e0c280a305a230145ff8af714b606261d480d6830b27545568aa1149a2a9c52e80d79b4e362475d40a3848e0b4403b8b13123e2b1204bc1f509ea0fcc08180a301ae025c6008c1b188e2aa461e8b85055204e400f804b06fa30b450f824700a61aac38786a30ab61574067c3a9127a0e5c14780cf0609035e4b089b1140628744f78ea5126a04e420e83a5048e0a3a04bc0a309ea040c13380d7033a3904652802b18ee041c0dc81d1031206146d18d5d1d8a18243058453045a03040d38211012e34a42b0830f1b8906e61b681bb00da01ac1df8211035e08b20d3c02b020e390427a810303a206240c28da31aba3b14304860b045a030415b8211012e0ec403785d90c560c9a0cec26703ea29240ce82d1034e03a4526817914d1069e57b817916e9067613382d1033a27545468aad149a3aec13587150d7e3a4a0cec0e9180a2bdc1d480291d76354c38a8bd30d7e3bdc64540e980ee091c1d480e1055a14041368aea81af13d4081897d0396074c4d283671a4e35a467283a501ae33346ae819d042201bc1df83cb01d204ce5f7859f183d03a60748a8d01eb167c55640e981d209040f740e9851e038420e8501018a3b542be40d785be035c11681f301790346280826c8147028c514859f13dd028e4d3809502a213d408180f5134a374a049c25d034e299409980e901262e9c601807d0371024e0b08c03181208cc0dc8bf3012634e45fd409380be134423683a713f613d4081822916f203445a4815d1a2a01544d281d30146024a114c10313f6054c02a89a5014608a451e8b4881d3069c074813384ba069c5328285066a0cf41a2834102661cdc03e84d715f20ebc71184ef032a2b340b9840f11c504ce5cf8ba500ce2b640b18b311c4604cc46b434197462fbc5ff837d00ce0f8457b840106810d162d48ba317de2fdc5ff837d07c20fe41a0ce2302c62dd45a289f50ab2301219ec25d034e0cd419e85a908da2e8c5f784d51c622d140a0850505d10cf62d48335034e09745f78bf700ce2e8c57b804d133a301219ac25d034e0cd4142433982ba03dc2b58054866b16a419a433787560eb45f6433597de019c69c8bf707522bdc026816117fe11b41f2802913823012142c1a7050a2b82198c60107410a1603380710b520a12099c0230266023475886cf0e010ca60118eb10e061c3c76f8a92850b069c532832909e612141f08067151a2bdc1288331050a2d144cc833486632a341288d39151a) (q (ReplayFast.packedGroup 6 0x9841138e4b0d2d011603e8079008901561b78054808b0114006812304c616740cc404580be00340058263008a028c01dc00b09ea0dbc697803b0b0e136c00682630ad204f412b81251c960a6c660822304e6349c1708da31d8a05ac6728453179d0116006800b04c616744b88697001a00e4005403b801600342b4813d04f20dbc26d8939021d00e612b800d0ad204f46c0800a801b16a40d38997001a0a040058332801b003403e81a7132e16a4067400d834e265c00681ad075a00f2006c1ad001a00e40248187075e00ea01cc5a9035a00341138a7911262a8c64d80450072314453040398b522ac40d3809f029a037c01c8ab4808b089c08184f103f20612006c1ad035e063469c81b3001a011404585a902ba161c068408b8b5216740df4045834e00942d483ad132e0f5c15a8da70846053402282e70e161c0c38486e30e1e190405680890012000c047808b02420bc407586c9191e104451e83b708da10d40dc839919d2060c61b400d9a7206cc2d481a7075a040c2d98beb09ea136c2c3800d02de054c106418d8b52069c01d8b9b075e38c41bd8a95014a2cec1d6818c801b0ce40ae89671e0a00320dccb811d0a2b4a090c02503ca07ac1208d61024106ce2d481a702c2265c1eb8c3517d22c740148d53189d06be2d4859d157106b62d4800b174d069e2d4859d184d067614e800a833705bc6dd88d682ab055469e863c833301fc5d440f9849a108c0a6806e801b03dc6928c5b089e003407c8dd2830b32cc00782930309061e11381c3030e326a0c2c1d302aa0612024cd7904be01220c9c1671ac9063615a8918807313ac0818281046600e462e8d17129a074a0c3c00f030b089c77c825301e2173c27c8d8282ff089c77c82531e0233c20afc00b1b7201c20adc3a5023904de10a8de90a4d02fe278815f191210b407d80bf039637ec009834705f904ce3528c8b01da0d2c23b412b84b61a946458e03060224c41a58a0481b7125c4428e67052d034e0128e1e80b702540ab805b078639544f087e50336034c71980da824b095c1b784f51a5e0a6c13880f584e6317c07a8d3b03a1015672581e31a5e0a6c18181ce8087055c71680550786010a04cc3eb013104862858b6e813318d404c410582a6393a07ac2cd059e13d430585ca81e3352c5188cf081d3020c57240e18c060cc2068c59d03f9033e2ce8b22817b167452940a38b3a1a5a04cc56314a1025e027871080e7095c0f340638056056c031804080df18a41ef850d08f601bc38583bb099901be1ef8e7d08f5012e0c9804b046201ca02bc1d90d4a0c34008809b1aba380a025c47f09fd00be00d802e807f3574020401788f2005c0fd40398b7e17342188ea4805b04e4156400b807e00b40058e25007100fe005806f005a00fc01c804b005a377c13280570b42002a037c02d0096099400580391bbe00fc5f78a8d07c6007c0378bf680af0bd457f404b805a36e4016800b007213ac081804b1bbe00fc52481ff05a2038403c80f4809700b400580391bbe00fc5f78bd317ee2bdc602802900ae1c94546403f807e00b400580391bbe012c0b085a30591012e01f802d001600e46ef804b04ca292416880970132099405140999bbe2c4c0168265149a375c567813901d1025e005802d0072377c0258265149207d403b8185005a099407b802d001600e46ef84eb0209012e02580579b7200b2025c02d001600e46ef81f514920b440258a81149a3b04556404b805a002c01c8ddf05a229240fa807715d62c4c122804b158a052c50786b30dea0262025cddf1bae012c0ef80d0805b002c2d9802c807f16e4005402d805a300c2d3800a805b16d4005401789d6040c0c18e8a801700b4532801702c2002c02b8ddf1a72040c2758e5300fe2c2c5888b1f15aa0f5c1d3803f008a2b2a01fc4eb0206057468a81d3031a1d7405e800d1ade00fc64d402d802e36e400b805709da040c7298d3902c2002c6ef8097019e00b42db82aa805b0eac01640cf80ae005c0b08097001604ac27681031ca634e46ef804d019e0cdc078802902422fcc5fa8b7117e211bc4e0412180520cdc0b0812b0242302c6a981b317a90486090893d0e221c142c98da7169104865a589ed16f503c65f68bf916e601145a140cf80fe002a00bc00b00ae377c14480571bbe29240ff80cf09da002c00b81031c4a0b4407880f5948e00a454983d70ad204f46a98a7f19160b2c489827f059a35a2078c0571bbe002c03c80cf01c3167457f40cf80ae377c005808500fe1694529402d875a2c0200bc0571bbe3a7c0168017019e015c6ef800b14b638941688a891bbe291c0148328805b015c6ef800b019e3894168810300f229942768a49052200b40c181cb024e0382016c00b00f2015c6ef82910241005e02b8ddf1d3e03d402b80cf14ca002c6ef8a4903fe13b42ea8dd701e2005c1d38121151e321c01683f504423332090c07901c204dc56640179c4a005a07ac0571bbe3a7c02b8ddf0016033c5248dd711b20f6471282d1074e03845238a67009a00a423789c11525038612880e0819f015c6ef8e9f0b62002e02b800b019e29946dc8097180605845ff8629168a2fbc07a8b7508de141417240f589da040c72940cf801636e406740d9873a392406c40cf819e16ac62540cf8016058402b8097019e0c7c61f40cf81ea) (ReplayFast.packedGroup 6 0x2ac00b822d014a09e41d78e251ad638d46b7822b04ae158c191823d006e368408080e11bc2263412e40a5802e027c05580d7030a092c15a800b072614840928ebb074a35ac0528c7704ae23ea092c01701561c4435689e30e9a02642cd825c81af08b40058103050208cc1308cb0815702ac2c9801704fd02ae00b820c80f324f41d481f0802f002c1408233033a017c081801701ae04946b583a5075e00f40a4807904c232cc470850106921c0c3878ebb0332061c0df8c5d015505261d282da824b067406b8017053a014410d81ff044e0a0411981d105be04840a4836f024a04040aac15b13d9052609081d102060a04119809f01560e9408e8181088e133c0b581d281c30a0411983af006235ac0708d3c81af0a7402f80d7007a05f41d288931ad60b7c06ec21b03fd035e08182810466035c1d780311ad638d46b780e1045634f401b832281af035c1d28d6b1cd6086c0ff849c81af005c04f805105fe040c162807904c2089c659800f1b960da468f40798242035c0d6401780be05541d283af007a005c02f8155074a00f41f58149058a0ebc081807918e605541d7805f074a00f40a482c507d601e4278810308060f8c00d809f01ba09846598ed10402009c28085130dd20e3468b82970e0605bc134828a81bb0fac0a482c507c606b40e88029127a1c4435686d10e0a00cc6e78887048206042b180dc80f30df400d804d044e06b40e88029127a0234388869f03aa01e20aac4f102060a746b58e6b1c6a35bc49a821b02aa07fc13882de82ab0a04119815483ff0f8c149419d87c6006c03b8233001607fc2788149033a0e946b58e6b043603c4149c50b04960c720cec2e7020606741f182c501e209844498227196606e462e88e11a2e0a5c280816f04d2250c1c641ff833a0a4c26784f509d608140ff820b02960b0423683a505de0af2149c293040a1b0c65783a50a160af673580f08527027c2b1810300a2092c078829313b6345c70281d2855f0d1c13f412f828204ba14cc0811205072604080e8838b0c342cc82cc825f04bc0f540bf838a02fa07dc15101f60fa40e48d551449010e0c2825104d605d413f805f00860dec0ca835d049a0aba061c0c30ece0a6415e88d086e30df41ef8d5a86db237446f85e919f2146a1b5c0f90301093e026846f02e2093a1b3c07b05990d56005835486cb0b3403d82c886c7081411180f901e106760ce833086c30e944f6435f8b5e024a1aec5050a0e0612064c47901910d6e03d82b08533030c3b38ed481630a64058829e86af01441aac05f00e10d4e097814505e50d0e24283e706860c3a1a8c0eb030e1244116433d8e8630ec19e42d3844e094c0ec80db057308dc15c82d2869f143423d824d0c490d1e0ef89ed059504c60a6813086472304191406f849a01ba1a2c25b1471081e25a810083bb07746f441db820e076a098c0230261069621181a48407080c250820685ab0f9416a434187be354a19fc3e7129d0cf635b874300ca0b8c08943238ac6095c6ba8de91b150c262de830886170bfc08c427184ae0c8a077c25109220c6a022c2530089036e0ec82530572036c139827101dd036e0ec825301b5099e39e86a50616015a006c00d04cd0bfe00682fe82f700340bd4295801a0a5204ec00d01390ce60068cf6866f00344e84335801a26ba199c00d11d90cc60068c48865b00344d84329801a2872193c00d12b50c7e0068aac863300344af430f801a2aaa186c00d17850c160068a26860700344ec4301801a277217ac00d14e90bce0068a6885e3003455742eb801a28b2173c00d14510b9600689c685c300344c542df801a2f8a168c00d185d0b3e0068c44859b00345e042cb801a2d5a164c00d18050afe0068bee8563003460242ab801a2ffa154c00d13dd0a460068aa6851b003461f4289801a30f2143c00d15510a160068bbe84ff003460e4279801a305a136c00d183109ae0068c1a84bb00346104251801a2eb2122c00d160508fe0068b4c846b0034500422d801a280a114c00d16a9088e0068b58844300345a94217801a297210ac00d16b508460068b36841f00345a2420d801a307a105c00d188d08160068c4083ff003462641fd801a30020fdc00d174507e60068bc483e700345de41ef801a2df20f5c00d1655078e0068ace83bf00345c341d7801a2e220e8c00d16d9073e0068b82839700345c541bf801a2dfa0ddc00d16e906e60068c308367003461641af801a2d420d6c00d17b9069e0068aa083330034615418d801a2fda0c3c00d142506160068bda830300345f0413d801a2f4a092c00d17cd048e0068b96824300345ef410f801a2cfa078c00d17c903ae00689de81d3003454b40df801a2a32068c00d12c1033e0068ac4817b003458c40b5801a2b7a051c00d1629022e0068b12810f00344c44085801a2c32041c00d149901fe0068b1680fb003458d40459a0603c201dc00d001629d201cc00d00162e8a006c59d00fa00340028083001602145d4400d80fa167402280e900161674022800d0072089c1308e4b00fd00e62ce80450016264c2d98b27007200ea03fc5b3164d01f603e807f010e0014005821680ff01f4002859d0302003201cc039001901f603e800d04c6057a03ec045017901e612b80b4808b01e403f8045001a09942ce805f152624dc2ce800d008a)))) (q (q (ReplayFast.packedGroup 6 0x23409a804504161c0436a86bd02f210041f280ad04d201940038d910ada0832056c02d0446023409a804504161c0436c840100020c7c007804d015a0dc410640ad8aae33ca022c02d0446003c2378001063e011403a830d07ca05c451586d50d7a38940dc837f07fa01ec749824f1ab20ac2016c02d061a003c1828001063e01ec05982b0805b003c0008eed063d003e106802d00020c7c007897f0015003e07880ad06621434007820b02f2042402f8195061a0cc40788001063e121403d8629049a0ac412a836c815b00b4000831f015a0c3403d8263056102b6000899f063d00b60788223004204d4046802d04161c0436986c1041a108c056404f8016013a056c2b5015900b6111846f00020c7c0228075061a05c451586d30e0e083428689d2801f0834078800f061a02ac0eb817100ea0f940118629015e1d2435d86d3014a2aec69183b90aae000c016807b04aa0ac2057c0750e0e31b47128282815702ac007830d06b602fc1a6800f061a008c0a380750c520b9c1828569090a04dc1118227199e337c28082b30be21ba4680820d13b6108c0578723124e23240d1811711c902fe0ec802304b20b9c03a8569090a02fc09b85d3040502fe007804e8157003c1868023028e01d424280ab01630d8c10640ab81e218a404a8157041a01bc286841d0185025e4478ccf19be045c2f88f010dd21c8c44540759c4a01d421389cd06620b440148097015609fc1698079059502ae03a800f06c9025e03a82df00ea09fc03a802906820cc203acdb90045013e1ad830c8047000407480230e22013a011c00100ea008c21183df0e0a09dc1c540758002003c10b8075061e03a4068831f00be01c471280ff034e00a41a08903044e32cc13080b080eb00042c9831e809f000418f8e251392069a007c01d0002003c18f804f05e6375c10b84050312069a027c001003a0c7c06885ef001e0f7c0058e25034e275401489ed1aa6085c1698902805b0c1c0868e1c803b002c4bf804f09d60074016826303bd00b6022804f09d60074016836f0b2a072a016c4eb003a013c007802d046607ac07c81d10e9e0efc1e182a5078a097c1968c8504e6087c14f404f809e11bc27580450806003c1be813b00ea26ec13182cb05aa1afc36c809702de345a052c24d1ca1025e12a811100060194134829a80eb25fc1b7804f008a085413185950595013e007802d04660552022c00f005a08cc27582b112fe088c0ad801d13da075a00ec18302a600744eb898f1c32233a016c2810015003e2758001001e0f540748235041a0fbc201827f0ab2002c69c8103023a09e472983a506fe00a4696809703dd00761b78104801f002c0008e0f01d10006007820d001e0b9c000822301ae0a04119801d05a603c200ec00f005a000411180d700be01d4186824b003900b600780011c62088a00ec2e7017e03ec1418205005a075a007c0e11c62003c0708045024a035c02f801d01d604840d6818500ea048c07d89bf03a2272412b813902f21c4438a86d10d7e355c1718e92803b049400e80db003a035c02f804f137e164c13f404f80ea013c07780e101fe011406b8351018d013e00e8029074a03cc696401d803a014409281f5001e038407f840301ae066413c818708da01d418d80fb053a06fc168850b027205e412b80c7067a0e94504400f808a02ac05280ab008a060471281ad06fe049409083e706060c0407580e101fe100c06b82810466000402f819f01f613ac08e818503a20e942908ebb003e26fc38882570ac61c1402781dd071607dc2ae855b0a56107420f86a90d92039444684891122397c00782b71a6e3b52055c12501560a24712819901b7124413640ab8156038407f804501ae0a04119805f1c620d4406d83a5023a031c0d989bf04d5036e0708e3101b609e475d80f38e221ab419f40db81ae0384718804506a203ec1f384911b5206fc38181390e1e0b1475d8278818f0a041198d4d1c6a242a055c0e11c6201d4077404581ae000411380c701e602ac00080d7024a01140638149044e39ac1408233029e054419680da82a303ec0a88a250b9217f42ff8587089e35fc11d82ea829308840e7832901f504de140823304a6076415c40c7808a035c14082330002094c0ec807504220b9415c88d6808b035c1138001008a031c07980aa818f0004783404581ae0a0411982d301ae094c08481d9044e031c2e483451b060f2c1e28044824b035c07081251c6204dc03a80ef024504de07080d7024a0a04119807505ca0b4a092c2bb07e90386000805100be038469c866c81c30004055c23f035e035c00083a91392124438880ab021d035e005835680ef11b46a8403789b209d200bc01b029636ca000c077002e00dc119801700ea07ec00b82510002389418d802901de24f41d481230e2202ae3828efb0691000600b825107c60df4142800111ae0be438f855904960b3406b81228003027c00b833704a20f8c05580d70246046435986e3000203ba06bc01704a2017c449831b081600a403c813303e502ae2c982cc8003095c2b18285013e0cdc12882e500a20ebc133812304960ad405583eb013207e416c864511fa00046e382c28157048c15a809f03e605b4211889f146a228a052c075024500de03a830c8003140409b8dd1000223ec2a088f6802f005c10681030016) (q (ReplayFast.packedGroup 6 0x22400480ff03d9008e000802900462bc4131807f049a3a2404582450c521b6c2ac80bc8053000401480cf048a38c41d48084805300040118af104c601fc0148e89011500a6000802c80470004170808700460b4c06740238002295c045826300fe18a46bc82270036067c04f809702cd006e00080b500362bc4011808302c2070c4b5808b048a01240f18361019d008e000801b15e2089c05a81031ad6224c65983a5048a0214013803d04c202f439f88e08037000405a801b000201f4011807f0002098c041824b005209141f1802f0e1a1ad40c7803303c60184067402f80020f8c6d48c7d074a02147188d6b01ba033a014c00104c6020c043808b07ce08bc19f80a30d5e04743838245004b0e946d44023804600040458245053a03e4041897f019d008e00080248037000405a802300fe000400d802582c200a40414023800202d40128023019d006e0008025019e022c00d807f005b03e4122402589ea000407b836f03a6049c0ae8083004a01fc014c29d0489009600080f705c2031c1d282c50489008e00080b50132006e00082630106136c122800102de022c00d850b014602440c181e280370004045842302960f9c00d846d004602d414e807f004a134c03e836f05ee2bc4285802e804b000421182c705de0e947358af080470004045846d0846052c1f3801b013e014426a86df01960bb439787350482140436086b504120c2c57840118002033c2118244801b04bc0e781290441001e00382ab00020014045400785020044146800b03e601746dc8290800300340008281008900060068001063e0ac47448006801b164c0064007800e0034008c59304090036000800d061e004402f80710022002a00ec287040e0bc2008c00700020a4418f809903d100366dc800c801f0ddc456400d801a0954164800b06cd0036003828d07da0162003c00f00220424242800d004a00b40078001003a069c0118287002211b40038001050e05e4014803b0e2a00044e480e88077100c35f86d900ca044c134830700e500b60078354803b003c000800700460a1c00881791c62085c201802d061e15641a18109090a0cec00e8d90805b003c000800700460a1c008810902f238c410b8d7706aa095c20186d10e7201dc178846d0bde121401682f509aa00fa016c4f502d60152008c00f090a07d4000800f00460a1c00882f502ea0bcc0038403005a1ae435e872d0e7612fc219803b00620ebc4698213042e1b7c074403b800e00040078023050e11b4201803b009a00b435c871900220bd426a81750d7a1cec260858f0d761c4c0d3802907362754074402d801e000400882f500460a1c003807b01be00b418784d502ea11b401f81a700523a4c13480e91916354c481403f9c62224c10b890301d20504177403b8002003c00e402d801e00b4007800100220bd40118287000e156402683e51c12246a016c00100390046007800105e6003c000819f00460044012803b0ac6000427a80d10bde095c1b781dd01ea095c11240258002003c0de8006803b0df40744011801e0004178859b000d003e027800f00ea0b3c01f80430596108c00e8025005a004415a825500de35840ef406f82f2016e0c581c6807f00b4131800f04fd00760078011005a00744cf896b05bd00760168011001e007413281c31d020aba00ec02d001e098c16f400f8022007401f805b000e1564201804d001e010c31483e50452043c23680a4808700b44bf8010807f00b4008897f00b6010c003855907ca00440268629030a093400e803f1c121d1c046405b805a00444b581c30e9e0f1412f856903b20b5a021c02d0022017c1be801d0086097c0e1874f03de0f14314833313b6255c0ec8c8506960bf43de4043805a00444bf802d06fa06141268629047e0ad412a87ef01521f72008c011008600b42428192802300440a38043005a016c13182cb04fe01d4167846d09aa388417783a500920b7a01fc26b06d608a2007c0f9001e0602008c251008608440168007080601340088285001e098c166400f88da0f7c1be8559001d0046021821108460534172802d050208cc003807500de048c12f81d9046e05fc4498011007e0c6c0138078814b0df438b80a48087013c01682810466001c02d842705a601d47078e3105be010c1ea8ec105a102361ae8578809f098c016c02d00f6013c0058db90599013e027802c80b7164c003402d805a001c201804d1b720b241f2855900b6055c0dd846f1c62063411c871113920afa02dcdb9059218a41f28d67057e04f41be8295069e029420e87470d4611bc24381bb012a030a016cdb9001600b402d836700f6084407c825080b700b410782c901f20afa016c00b090a00b409e805b02ce359a02dc00b005a0b24314813d03f6121402f825903b2359c02c8317012d013e2cc8006805b01ec0e2400f9c260a8a003c00f0662000418f802d061a001c38d81d6805b0d6c00783310002098c18f400f805a003c00381d700020c7c242805f009e0c3403d82b100b602c2027c00f00020c7c2b4802d090a013c1af82b0809f09544b380b0805b001c05581d6801f001c0eb800f0156082a007c00f005a013a022c07b00160c32016c00703ae000418f8d7902ae08341118325074a0122007c001005a0c7a003c001063e003c003802d84ca0cc2003c02d0446) (ReplayFast.packedGroup 6 0x128c25381170aca371470680630a32042c2858888802f00ac00a856f00d609ec1188e0d13d6128c25381a100c6039c0d881a910f900560c8827d00d5004e4a38931113e128c47c81b10352220446d81911c19003600180010052004c000800500660054006802508da13541ff86df1c421cac1d2808100690036000800d000a00cc00a82870dbe1cd436e814709aa38841d280df132e00ac1ac80171c1606da00bc6df0e661bd40a3846d09aa0ba42808319064e04241ef8177002e090412d8903056a03342878503016e0cac04786130611005e2b18580802b38540064013844600340008015084605041ef800500560ac404082a7063e082c4c180590de2388407882410e661cbc1d286e30d8200ba006c00d002e004c1798005010206ea009c00d002e00045928017090a06d4033400d890a00340008003002200144cb841d036a004c01b8217050e38944ea89ec806f000c0028037010207f47128a21031900de00180050102083a009c3df09aa1bc40b9873513ee1ad41078013042d00ce1078081042d009604081fc8047006420b826e8003083400080050b3e0afa00ec001003a001415f401d804600da000c0010489005e00081e2802b000405e4011802e0074001802b00660044002800b002a05b40b4821303aa049c0ec802504a21d4c091401d8066007c00b4015806600e40018011000a002c00a809f02ca03a44cb80a708f2210c00e4039807200cc00180050016004400a809f02ca11e41288997014e210c08081f8802b004409380170066000c002800b0056005401282e504a20bd4123821101aa048c72182ac804b00cc00b8081003f167c18f4015800600140058997006d004e00f83e3048e014a008c0130066004410b8003000a002c17a80e9002e04fc1ac8025000e108c45e801512060ad409688ae802b000c002800b002600cc008821705ea04fc00b835901d200940038423117a00541bb899701a217bc3528c8b02560d2c5b48c751aba182c44c4025800600cc00880e9132e029c0e6801c802300ec0f08017048e009400f801300060014005833707c6014c35787070d821acc371803d000e004415a81310846369c4578ec50aaa231a008c0170026000c002800b002100f60018025132e158c01d8017048e007c009800500160cdc1f180530d561d0c35986f507d6091c001800500160cdc015808104220ad401e86230c6a05ec197403d874612c4064806d08d6066a01dc003004a265c00b8247002600140058337006600ac05c8081138a0844091856303b21a94645825b00320d2c451805708460a8472f8007074603b2012c003000a002c01d80168027005c0198003000a002c01b8df50112004c3b280031ae6005c01980050016265c012800701fe0314159803d05ea0344179835301aa240c1218359007e0c1c050827d04f624fc502821d112d00fe0ac8d8e807b00940038017048e00cc0fa801f007a014c07f80c51ae61d946fa801301121aac3a1808101fe000c4cb802b000a002c17288d701aa363c0918307014209f413d8a05008e0e9416240258006265c6fa808900261d9401581071ae600cc002800b014e00fc17282f5050a235c06a83e308e2048c19c818f0d561abc3a18707022a0c1c050827d04f62da407e80c5140a0094023403f8006265c002800b0066005c0158765014e35cc01c831f032e0e8c31a85a305e100e60408016806f072412840178006001401c803301be00dc10782bf07c60aa44cb80d5027a005c3558743007e07f402086b30dc6092c07f8003005600640ea8005027a00cc06f82bf003e03041598ce303c9010604480950ace06ea01fc0330006001406f82bf07c600e41548997006e083c06a813d002e1abc3838e2518fa063201bc0330006001406f803902860afc4cb800b013e00dc053800702da3894211803f027a096c27b809d118900fe0018005057e108c019809f0016265c053816d01be00e40a183e30496005c45186ab0d5e1ac402587430d8231bc0d281ba806f000c00282b1057e00e40fe83ff006e001c36f8e2108da135439583a5006b1c7401a83a9031900de001800503fa0afc4cb8037037611e4421810114c900de001800505620ffc04f82bf132e00e4019800b021200dc0b281cd14c900f6001800500160cd201dc08104a100ce00180318052008a017cce7043604c2016c003005336e44cb402787fe00dc0494023804636e413f402380060014574401b800600144c182bf04ca2adc13f401181020842004c2990279000e0008003005201fa001c15f0002006c01180830012022c0a2824500062bc4285824b058a0e441d480111c620212004c001048a000c578850b0046020c1f1802f0496046416286b30d560e941d486e30e86021401886f9014600240f18061019e154c0ff401782860462001cef90002089c04382e1005a01fc00183eb048a008c041801f07c602f400d819f0a02144c2888cfb002e0e3438188930e1e02146968397004e10cc630804101fe373422c84550c5e36f40b2809b03b5005e00080330489000e000824501163be428080330002089c0118083003e0f8c05e838d0e061c24449870f0c82021469680270006010407180ff002e033a019c3a911260212017c0010046020c0a1801a805b0004014c5930179002600080230106006c70d8dff019e))) (q (ReplayFast.packedGroup 4 0x602006c003000e00340078031120500564cb8000801f000c0028081027900360068003005607641098001132e0b7406a400d800e00340ec800300560044000802304b6265a006c003000a04f414c800d0241001e003800f002710b4008400f800600044cb8db9001e050c09f8216801f067c003800f00260592007c003033e00044cb81e1002228d40158005014e005400783c9093e11e424d88b1002e22b418881ab0236225200bc19f0381005600180050029001e0038147003a005c120802f000200b40104017800600044cb800518f6005c00f40218006001400fc01f01bd005e00180050002265c63d8017028e00ba00ec00d004a0082006c19f003a000c0cf899707de0032010c011083a000c015819f0052085c70a8e39056a0084179816f00b500be008841d000600ac6568001074a0a3a012c011083a000c0028017004a000428583908053009414882870052085c00e82910006001412480de8053004420e8e310002275406940258286051c14840138026050c09f8061042d004e001800500c200044cb8013002b0ad4019401383c20184008842b0586001400b8479001e005400940178496090c06f4013802202e400b8012802b11e4076856300d2045c00a81e6801f0c840bd800e802b252405c802b002a004421581e10002) (q (ReplayFast.packedGroup 3 0x4c00b8001001e03441d283eb000600ac00889d5080e0c4c06c8e570191003e0048081001d005e00c801700010066009800f06b2006c001811f005600140cf8241048e076409986a51916085c068831f0032101c1a584f7027e069c18a80570a42059445f4017801e0d6400d8011083a000c0158005033e005c18f81330d4a322c12d8407069608640d383150a42240200bc143051d003e008842d00060014007801b01be050c154811f0056067c00081d902661a942b18c8b04b60064203834b031a0c5402b83a902ca255c4dc82fa801f00540014009800600140048003000a058c71180bb1b72043c0e880f1004e) (ReplayFast.packedGroup 1 0x14000830d0b3e000c0fd40058016000e00280028003001c001800d002a002400d8003023e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22240 : (runProg 6 (evenMask 217) (s22240,get4 s22240 0) p22240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h52 h56 h66 h68 h85 h94 h98 h104 h108 h116 h119
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s22240 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4404,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z930 u66 66),(R (R Z6538 u98 98) u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1973 37),(R Z7662 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u8 Z367 8),Z4953,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1201,(R Z6951 u104 104),Z1201,Z1201⟩,(R u101 Z2320 101),Z3293⟩,⟨⟨(R u68 Z608 68),Z5459,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1427 91),(R Z7128 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2541,Z3620⟩,⟨⟨Z753,Z6124,Z753,Z753⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7367,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2802 u120 120),Z4096⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4480,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1018 68),(R Z6618 u104 104),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2134,(R (R Z7747 u98 98) u104 104),Z2134,Z2134⟩,Z3155⟩,⟨⟨Z471,Z5092,Z471,Z471⟩,⟨Z1254,(R Z7001 u104 104),Z1254,Z1254⟩,Z2365,Z3321⟩,⟨⟨(R Z668 u69 69),Z5636,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1511 30),Z7164,(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u52 Z2600 52),Z3670⟩,⟨⟨(R u8 Z782 8),Z6216,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1815,Z7425,Z1815,Z1815⟩,(R u56 Z2867 56),Z4164⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4560,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1095,(R Z6712 u119 119),Z1095,Z1095⟩,⟨Z2222,(R (R Z7806 u104 104) u119 119),Z2222,Z2222⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z509 u66 66),Z5146,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1357,Z7038,Z1357,Z1357⟩,Z2406,Z3415⟩,⟨⟨Z684,Z6032,Z684,Z684⟩,⟨(R u27 Z1571 27),Z7212,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2657 52),Z3762⟩,⟨⟨Z815,(R Z6312 u98 98),Z815,Z815⟩,⟨(R u101 Z1890 101),(R Z7465 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2931 121),Z4252⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4664,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1134,Z6914,Z1134,Z1134⟩,(R u108 Z2271 108),Z3270⟩,⟨⟨Z560,Z5266,Z560,Z560⟩,⟨(R u91 Z1393 91),Z7076,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2460 u44 44),Z3491⟩,⟨⟨Z712,(R Z6072 u104 104),Z712,Z712⟩,⟨Z1631,Z7291,Z1631,Z1631⟩,(R u101 Z2734 101),Z3863⟩,⟨⟨Z883,Z6390,Z883,Z883⟩,⟨(R u37 Z1911 37),(R Z7541 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u57 Z2952 57),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z935 u66 66),(R (R Z6561 u98 98) u119 119),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1999 101),Z7675,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u108 Z3090 108)⟩,⟨⟨Z406,Z5006,Z406,Z406⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z6972 u98 98),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,Z2341,Z3300⟩,⟨⟨Z618,Z5492,Z618,Z618⟩,⟨(R Z1473 u21 21),(R Z7134 u98 98),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u52 Z2555 52),Z3637⟩,⟨⟨Z758,(R Z6138 u104 104),Z758,Z758⟩,⟨Z1733,(R (R Z7375 u104 104) u119 119),Z1733,Z1733⟩,(R u56 Z2811 56),Z4116⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4504,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u68 Z1029 68),(R (R Z6624 u104 104) u119 119),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2150,(R Z7767 u98 98),Z2150,Z2150⟩,(R u30 Z3178 30)⟩,⟨⟨Z480,Z5101,Z480,Z480⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7011 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2376,Z3341⟩,⟨⟨Z672,Z5736,Z672,Z672⟩,⟨(R u30 Z1518 30),Z7176,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R Z2644 u116 116),Z3719⟩,⟨⟨(R u8 Z786 8),(R Z6226 u119 119),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u52 Z1821 52),(R Z7432 u119 119),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u56 (R u52 Z2871 52) 56),Z4184⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4580,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u30 Z1110 30),(R Z6891 u98 98),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2257 108),(R (R Z7815 u104 104) u119 119),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3234⟩,⟨⟨(R u27 Z518 27),Z5163,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z7050,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2431,Z3432⟩,⟨⟨(R u30 Z688 30),Z6042,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1586 91),Z7235,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2661 52),Z3813⟩,⟨⟨(R Z824 u72 72),Z6328,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1895 101),Z7476,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2935 121),Z4268⟩⟩,⟨⟨⟨Z346,Z4684,Z346,Z346⟩,⟨Z1148,(R Z6924 u104 104),Z1148,Z1148⟩,(R u108 Z2275 108),Z3274⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5376,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),(R Z7085 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2467 108),Z3564⟩,⟨⟨(R Z721 u94 94),Z6084,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1649,Z7301,Z1649,Z1649⟩,Z2753,Z3875⟩,⟨⟨Z906,Z6458,Z906,Z906⟩,⟨(R u37 Z1915 37),Z7554,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2977 121),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4444,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),(R Z6570 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R Z7685 u119 119),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),Z5049,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1228,Z6979,Z1228,Z1228⟩,Z2350,Z3309⟩,⟨⟨Z640,Z5591,Z640,Z640⟩,⟨(R u30 Z1501 30),Z7144,(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2574,Z3644⟩,⟨⟨Z764,(R Z6162 u119 119),Z764,Z764⟩,⟨Z1737,Z7399,Z1737,Z1737⟩,Z2824,Z4132⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4520,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u85 Z1070 85),(R Z6665 u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2168 u98 98),(R (R Z7774 u104 104) u119 119),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3195⟩,⟨⟨Z488,Z5120,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7024,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2380,Z3376⟩,⟨⟨Z676,Z5774,Z676,Z676⟩,⟨Z1553,Z7190,Z1553,Z1553⟩,(R u52 Z2649 52),Z3746⟩,⟨⟨(R u8 Z795 8),(R Z6264 u104 104),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1873 37),(R Z7450 u98 98),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u56 Z2875 56),Z4204⟩⟩,⟨⟨⟨Z247,Z4600,Z247,Z247⟩,⟨(R u30 Z1115 30),Z6898,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2261 108),(R Z7848 u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3260⟩,⟨⟨(R u91 Z541 91),Z5181,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z7062,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2437,Z3443⟩,⟨⟨Z698,Z6056,Z698,Z698⟩,⟨(R u91 Z1596 91),(R Z7257 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u52 Z2665 52) 56),Z3833⟩,⟨⟨(R Z828 u72 72),(R Z6341 u119 119),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1901 101),(R Z7488 u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121),Z4288⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4704,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),(R Z6936 u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u37 Z2291 37),(R u56 Z3278 56)⟩,⟨⟨(R u108 Z595 108),Z5405,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1402 27),(R Z7093 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2474 108),Z3596⟩,⟨⟨Z726,(R Z6096 u119 119),Z726,Z726⟩,⟨(R Z1653 u94 94),(R Z7333 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2762,Z3883⟩,⟨⟨Z910,Z6469,Z910,Z910⟩,⟨Z1958,(R Z7646 u98 98),Z1958,Z1958⟩,(R u121 Z2981 121),Z4364⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4464,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z980 91),(R Z6605 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),(R (R Z7742 u98 98) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z443 65),Z5079,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6995 u98 98),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2355,(R Z3315 u120 120)⟩,⟨⟨Z656,Z5611,Z656,Z656⟩,⟨(R u30 Z1505 30),(R (R Z7150 u104 104) u119 119),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R (R Z2591 u98 98) u116 116),Z3663⟩,⟨⟨Z774,Z6186,Z774,Z774⟩,⟨Z1787,Z7406,Z1787,Z1787⟩,(R u56 Z2863 56),Z4148⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4536,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6702 u119 119),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2197 108),(R Z7789 u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3206 u94 94)⟩,⟨⟨Z501,Z5136,Z501,Z501⟩,⟨Z1347,(R Z7034 u119 119),Z1347,Z1347⟩,Z2389,Z3384⟩,⟨⟨Z680,Z5872,Z680,Z680⟩,⟨(R u27 Z1560 27),Z7196,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 (R u52 Z2653 52) 56),Z3752⟩,⟨⟨Z804,Z6301,Z804,Z804⟩,⟨(R u37 Z1880 37),Z7455,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2879 56),Z4236⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4640,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z6902,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2267 108),Z3265⟩,⟨⟨(R u91 Z554 91),Z5192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z7070,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2445,Z3449⟩,⟨⟨Z704,Z6068,Z704,Z704⟩,⟨(R u30 Z1620 30),(R (R Z7270 u104 104) u119 119),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u37 Z2703 37),Z3858⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6369 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1907 37),(R Z7510 u119 119),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u121 Z2945 121),Z4308⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4732,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1182,Z6943,Z1182,Z1182⟩,(R u101 Z2311 101),(R u56 Z3282 56)⟩,⟨⟨Z603,Z5436,Z603,Z603⟩,⟨(R u91 Z1423 91),Z7112,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2519 121),Z3613⟩,⟨⟨Z739,Z6112,Z739,Z739⟩,⟨Z1657,Z7340,Z1657,Z1657⟩,Z2778,Z4052⟩,⟨⟨Z920,Z6482,Z920,Z920⟩,⟨(R u37 Z1969 37),Z7654,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u66 66),(R (R Z6540 u98 98) u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1974 37),(R Z7664 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u8 Z368 8),Z4961,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1207 8),Z6956,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u101 Z2322 101),Z3294⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5467,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1428 91),(R (R Z7129 u98 98) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2551,Z3632⟩,⟨⟨Z754,(R Z6130 u98 98),Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7371 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2803 u120 120),Z4100⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1021 68),(R Z6620 u104 104),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2135,(R Z7756 u98 98),Z2135,Z2135⟩,Z3158⟩,⟨⟨Z472,Z5093,Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7006,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2368,Z3323⟩,⟨⟨(R Z669 u69 69),Z5656,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1512 30),(R Z7170 u119 119),(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u52 Z2604 52),Z3715⟩,⟨⟨Z783,Z6222,Z783,Z783⟩,⟨Z1817,(R Z7426 u104 104),Z1817,Z1817⟩,(R u56 Z2868 56),Z4168⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4564,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u30 Z1106 30),Z6884,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2254 108),(R Z7807 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3211⟩,⟨⟨(R Z510 u66 66),Z5155,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1358 u94 94),Z7041,(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2418,Z3417⟩,⟨⟨(R u30 Z685 30),Z6034,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1580 91),Z7229,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 (R u52 Z2658 52) 56),Z3763⟩,⟨⟨Z816,(R Z6317 u104 104),Z816,Z816⟩,⟨(R u101 Z1891 101),(R (R Z7466 u104 104) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2932 121),Z4256⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4668,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1137,(R Z6915 u119 119),Z1137,Z1137⟩,(R u108 Z2272 108),Z3271⟩,⟨⟨Z565,Z5270,Z565,Z565⟩,⟨Z1394,Z7079,Z1394,Z1394⟩,(R Z2461 u44 44),Z3495⟩,⟨⟨Z715,Z6078,Z715,Z715⟩,⟨Z1640,(R Z7292 u119 119),Z1640,Z1640⟩,(R u101 (R u85 Z2736 85) 101),Z3864⟩,⟨⟨Z901,(R Z6394 u119 119),Z901,Z901⟩,⟨(R u37 Z1912 37),(R Z7543 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 Z2973 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4428,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R (R Z6562 u98 98) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2009 u104 104) u119 119),(R Z7676 u119 119),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u1 Z408 1),Z5010,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1218 8),Z6973,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2342,Z3302⟩,⟨⟨Z621,Z5502,Z621,Z621⟩,⟨(R u85 Z1487 85),(R Z7136 u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2557 52),Z3639⟩,⟨⟨Z759,(R Z6140 u104 104),Z759,Z759⟩,⟨Z1734,(R Z7376 u104 104),Z1734,Z1734⟩,(R u56 Z2813 56),Z4120⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4508,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1032 68),(R Z6625 u104 104),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u108 Z2155 108),(R Z7770 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3186⟩,⟨⟨Z481,Z5115,Z481,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7013 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2377,Z3372⟩,⟨⟨Z673,Z5750,Z673,Z673⟩,⟨(R u30 Z1521 30),(R Z7180 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2645 u116 116) u119 119),Z3742⟩,⟨⟨Z787,Z6245,Z787,Z787⟩,⟨(R u52 Z1824 52),(R Z7444 u98 98),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u56 (R u52 Z2872 52) 56),Z4188⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4584,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1112 30),Z6892,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2258 108),(R Z7816 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3236⟩,⟨⟨(R u27 Z522 27),Z5175,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z7052,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2432,Z3434⟩,⟨⟨Z689,Z6044,Z689,Z689⟩,⟨(R u91 Z1590 91),(R Z7236 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2662 52),Z3816⟩,⟨⟨(R Z825 u72 72),Z6332,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1896 101),(R Z7477 u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2936 121),Z4272⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4688,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1158,Z6926,Z1158,Z1158⟩,Z2276,(R u56 Z3275 56)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5377,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1399 27),(R Z7087 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2468 108),Z3572⟩,⟨⟨(R Z722 u94 94),Z6090,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1650,(R Z7305 u119 119),Z1650,Z1650⟩,(R u56 Z2755 56),Z3880⟩,⟨⟨Z907,(R Z6461 u104 104),Z907,Z907⟩,⟨(R u101 Z1939 101),Z7565,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2978 121),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R Z6572 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),Z7686,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,(R Z6980 u119 119),Z1232,Z1232⟩,Z2351,(R Z3311 u120 120)⟩,⟨⟨Z642,Z5599,Z642,Z642⟩,⟨(R u30 Z1502 30),(R Z7146 u104 104),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2585,Z3645⟩,⟨⟨Z765,(R Z6164 u119 119),Z765,Z765⟩,⟨Z1765,(R Z7401 u98 98),Z1765,Z1765⟩,(R u56 (R u52 Z2860 52) 56),Z4136⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4524,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1072 85),(R Z6666 u119 119),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2170,(R Z7775 u104 104),Z2170,Z2170⟩,Z3196⟩,⟨⟨Z491,Z5125,Z491,Z491⟩,⟨Z1307,(R Z7025 u119 119),Z1307,Z1307⟩,Z2381,Z3378⟩,⟨⟨(R u30 Z677 30),Z5776,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1554 27),(R Z7192 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2650 52),Z3747⟩,⟨⟨Z796,(R Z6285 u119 119),Z796,Z796⟩,⟨(R u37 Z1875 37),(R (R Z7451 u98 98) u119 119),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u56 (R u52 Z2876 52) 56),Z4208⟩⟩,⟨⟨⟨Z272,Z4604,Z272,Z272⟩,⟨(R u85 Z1122 85),(R Z6899 u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2263 108),(R Z7852 u119 119),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u91 Z544 91),Z5184,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z7065,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2438,Z3445⟩,⟨⟨Z699,(R Z6062 u98 98),Z699,Z699⟩,⟨(R u91 Z1597 91),(R Z7266 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 (R u52 Z2666 52) 56),Z3835⟩,⟨⟨(R Z829 u72 72),(R Z6342 u119 119),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7504 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2942 121),Z4292⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4708,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1176 85),Z6937,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2304 101),(R u56 Z3279 56)⟩,⟨⟨(R u68 Z596 68),Z5409,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1404 27),(R Z7108 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2477,Z3598⟩,⟨⟨Z728,Z6100,Z728,Z728⟩,⟨(R Z1654 u94 94),Z7334,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u56 Z2764 56),Z3884⟩,⟨⟨Z911,Z6470,Z911,Z911⟩,⟨(R u37 Z1959 37),(R Z7649 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2982 121),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4468,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z6606 u104 104),Z989,Z989⟩,⟨Z2112,(R (R Z7743 u98 98) u104 104),Z2112,Z2112⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z5083,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6998 u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2356,(R Z3316 u120 120)⟩,⟨⟨Z660,Z5618,Z660,Z660⟩,⟨(R u30 Z1506 30),(R Z7151 u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R Z2592 u98 98),Z3665⟩,⟨⟨Z775,(R Z6201 u104 104),Z775,Z775⟩,⟨Z1788,Z7408,Z1788,Z1788⟩,(R u56 (R u52 Z2864 52) 56),Z4152⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4544,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6704 u119 119),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2201 108),Z7795,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3207 u94 94)⟩,⟨⟨Z504,Z5138,Z504,Z504⟩,⟨(R Z1354 u94 94),Z7035,(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2392,Z3385⟩,⟨⟨(R u30 Z681 30),Z5906,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1565 27),Z7199,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 (R u52 Z2654 52) 56),Z3754⟩,⟨⟨Z806,Z6302,Z806,Z806⟩,⟨(R u37 Z1885 37),Z7458,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2918 57),Z4244⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4644,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z6905,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 Z2268 108),(R u56 Z3266 56)⟩,⟨⟨(R u91 Z555 91),Z5209,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R Z7072 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2450,Z3467⟩,⟨⟨Z706,(R Z6069 u104 104),Z706,Z706⟩,⟨(R u30 Z1621 30),(R Z7271 u104 104),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R u37 Z2712 37),Z3859⟩,⟨⟨(R u65 Z866 65),(R Z6370 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1908 37),(R (R Z7523 u98 98) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2946,Z4312⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4910,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 Z1186 85),(R Z6944 u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z2313 101),Z3283⟩,⟨⟨(R u108 Z604 108),Z5438,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1424 91),Z7113,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2523 121),Z3614⟩,⟨⟨Z749,Z6113,Z749,Z749⟩,⟨(R Z1658 u94 94),(R Z7341 u119 119),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2797,Z4064⟩,⟨⟨Z922,Z6484,Z922,Z922⟩,⟨(R u37 Z1970 37),Z7657,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4416,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z933 u66 66),(R Z6558 u98 98),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1995 101),(R (R Z7665 u104 104) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3052⟩,⟨⟨(R u8 Z369 8),Z4980,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1209 8),(R Z6957 u119 119),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2329,Z3296⟩,⟨⟨(R u108 Z610 108),Z5468,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1429 91),(R Z7131 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2553 52),Z3633⟩,⟨⟨Z755,Z6136,Z755,Z755⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7372 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2804,Z4104⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,(R (R Z6621 u104 104) u119 119),Z1026,Z1026⟩,⟨(R Z2140 u44 44),(R Z7760 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3172⟩,⟨⟨Z475,Z5094,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7008,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2371,Z3327⟩,⟨⟨(R Z670 u69 69),Z5691,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1513 30),Z7171,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R (R Z2641 u116 116) u119 119),Z3716⟩,⟨⟨Z784,Z6224,Z784,Z784⟩,⟨Z1818,Z7428,Z1818,Z1818⟩,(R u56 Z2869 56),Z4172⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4568,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1107,Z6886,Z1107,Z1107⟩,⟨(R u108 Z2255 108),(R Z7809 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3219⟩,⟨⟨(R Z511 u66 66),Z5160,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1365 27),(R Z7045 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2429,Z3418⟩,⟨⟨Z686,Z6038,Z686,Z686⟩,⟨(R u91 Z1584 91),(R Z7230 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 (R u52 Z2659 52) 56),Z3764⟩,⟨⟨Z819,(R Z6318 u104 104),Z819,Z819⟩,⟨(R u101 Z1892 101),(R Z7467 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121),Z4260⟩⟩,⟨⟨⟨Z326,Z4672,Z326,Z326⟩,⟨Z1140,Z6917,Z1140,Z1140⟩,(R u108 Z2273 108),(R u56 Z3272 56)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5283,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1395 27),(R Z7080 u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2462 108),Z3539⟩,⟨⟨(R Z718 u94 94),Z6080,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1641,Z7293,Z1641,Z1641⟩,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨⟨Z904,(R Z6454 u98 98),Z904,Z904⟩,⟨(R u37 Z1913 37),(R (R Z7544 u104 104) u119 119),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2974 121),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),(R (R Z6564 u98 98) u119 119),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u8 Z2029 8),Z7679,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u1 Z411 1),Z5037,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z6974 u104 104),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,Z2345,Z3303⟩,⟨⟨Z630,Z5508,Z630,Z630⟩,⟨(R u85 Z1493 85),(R Z7137 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2560,Z3641⟩,⟨⟨Z760,Z6158,Z760,Z760⟩,⟨Z1735,Z7396,Z1735,Z1735⟩,(R u56 Z2815 56),Z4124⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4512,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1037 u116 116),(R Z6628 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2156 108),(R Z7771 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3187⟩,⟨⟨Z484,Z5116,Z484,Z484⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7014 u104 104) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2378,Z3373⟩,⟨⟨(R u30 Z674 30),Z5751,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1524 30),Z7182,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2646 u119 119),Z3743⟩,⟨⟨(R u8 Z791 8),Z6246,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u52 Z1830 52),(R (R Z7445 u98 98) u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u56 Z2873 56),Z4192⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4588,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u30 Z1113 30),(R Z6893 u104 104),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2259 108),(R (R Z7817 u104 104) u119 119),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3240⟩,⟨⟨(R u27 Z531 27),Z5176,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z7056,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2433,Z3439⟩,⟨⟨(R u30 Z690 30),Z6046,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1591 91),(R (R Z7249 u98 98) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2663 52),Z3823⟩,⟨⟨Z826,Z6338,Z826,Z826⟩,⟨(R u101 Z1898 101),(R Z7486 u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2937 121),Z4280⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4692,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z6932,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u37 Z2278 37),Z3276⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5379,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),Z7090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2471,Z3575⟩,⟨⟨(R Z723 u94 94),(R Z6093 u119 119),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1651,(R Z7312 u104 104),Z1651,Z1651⟩,Z2758,Z3881⟩,⟨⟨Z908,(R Z6462 u104 104),Z908,Z908⟩,⟨(R u101 Z1940 101),(R Z7643 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2979 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),(R Z6594 u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R Z7687 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z5060,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1238,(R Z6992 u98 98),Z1238,Z1238⟩,Z2353,(R Z3312 u120 120)⟩,⟨⟨Z643,Z5601,Z643,Z643⟩,⟨(R u30 Z1503 30),(R Z7147 u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R Z2588 u98 98) u116 116),Z3651⟩,⟨⟨Z772,Z6168,Z772,Z772⟩,⟨Z1773,Z7402,Z1773,Z1773⟩,(R u56 Z2861 56),Z4140⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1073 85),(R Z6682 u119 119),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z2193 u44 44),Z7784,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3198⟩,⟨⟨Z497,Z5126,Z497,Z497⟩,⟨(R u30 Z1324 30),Z7028,(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2382,Z3380⟩,⟨⟨Z678,Z5780,Z678,Z678⟩,⟨(R u27 Z1558 27),Z7193,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2651 52),Z3749⟩,⟨⟨(R u8 Z797 8),(R Z6286 u119 119),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1878 37),(R Z7452 u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u56 (R u52 Z2877 52) 56),Z4212⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4616,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z6900,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2264 108),(R Z3263 u119 119)⟩,⟨⟨(R u91 Z548 91),Z5190,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z7067,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2439,Z3446⟩,⟨⟨Z701,(R Z6064 u98 98),Z701,Z701⟩,⟨(R u91 Z1598 91),(R Z7267 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2667 52),Z3841⟩,⟨⟨Z830,Z6353,Z830,Z830⟩,⟨Z1905,Z7506,Z1905,Z1905⟩,(R u121 Z2943 121),Z4296⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4724,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1177 85),(R Z6938 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2307 101),Z3280⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5420,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1421 91),Z7109,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2480 108),Z3603⟩,⟨⟨Z733,Z6109,Z733,Z733⟩,⟨(R Z1655 u94 94),(R Z7335 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u56 Z2766 56),Z3885⟩,⟨⟨Z914,Z6473,Z914,Z914⟩,⟨(R u37 Z1960 37),(R (R Z7650 u98 98) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1002 52),(R Z6608 u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2117,(R (R Z7745 u98 98) u104 104),Z2117,Z2117⟩,(R u121 Z3144 121)⟩,⟨⟨Z455,Z5085,Z455,Z455⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6999 u98 98) u119 119),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2359,Z3317⟩,⟨⟨(R Z665 u69 69),Z5619,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1507 30),Z7160,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R (R Z2593 u98 98) u116 116),Z3666⟩,⟨⟨Z776,(R Z6202 u104 104),Z776,Z776⟩,⟨Z1813,(R Z7409 u119 119),Z1813,Z1813⟩,(R u56 (R u52 Z2865 52) 56),Z4156⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4548,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6706,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2203 108),(R Z7803 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z506 u66 66),Z5139,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1355 u94 94),(R Z7036 u119 119),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2401,Z3386⟩,⟨⟨Z682,(R Z5922 u104 104),Z682,Z682⟩,⟨(R u27 Z1566 27),(R Z7200 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2655 52),Z3756⟩,⟨⟨Z809,Z6304,Z809,Z809⟩,⟨(R u37 Z1888 37),(R Z7462 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u57 Z2929 57),Z4247⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4648,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1131 85),(R Z6909 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2269 108),Z3267⟩,⟨⟨(R u91 Z557 91),Z5216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z7073,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2451,Z3475⟩,⟨⟨Z708,(R Z6070 u104 104),Z708,Z708⟩,⟨(R u30 Z1622 30),Z7280,(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R u37 Z2714 37),Z3860⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6371 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1909 37),(R Z7531 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u57 Z2949 57),Z4319⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4924,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1188 85),Z6945,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u101 Z2316 101),(R u56 Z3284 56)⟩,⟨⟨(R u68 Z605 68),Z5442,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1425 91),Z7115,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2529 121),Z3616⟩,⟨⟨Z751,Z6121,Z751,Z751⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7354 u98 98) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2800 u120 120),Z4072⟩,⟨⟨Z924,(R Z6485 u119 119),Z924,Z924⟩,⟨(R u37 Z1971 37),(R Z7658 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4420,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z934 u66 66),(R Z6560 u98 98),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1997 101),(R Z7666 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u8 Z373 8),Z5003,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6958,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,Z2336,Z3297⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5470,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1447,(R Z7132 u98 98),Z1447,Z1447⟩,(R u52 Z2554 52),Z3635⟩,⟨⟨Z757,(R Z6137 u104 104),Z757,Z757⟩,⟨Z1726,(R Z7374 u104 104),Z1726,Z1726⟩,(R Z2805 u120 120),Z4112⟩⟩,⟨⟨⟨Z88,Z4496,Z88,Z88⟩,⟨(R u68 Z1027 68),(R (R Z6622 u104 104) u119 119),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u108 Z2144 108),(R (R Z7766 u98 98) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u30 Z3174 30)⟩,⟨⟨Z478,Z5097,Z478,Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2374,Z3339⟩,⟨⟨Z671,Z5723,Z671,Z671⟩,⟨(R u30 Z1515 30),(R Z7172 u119 119),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R (R Z2642 u116 116) u119 119),Z3718⟩,⟨⟨(R u8 Z785 8),(R Z6225 u119 119),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1819,Z7431,Z1819,Z1819⟩,(R u56 (R u52 Z2870 52) 56),Z4180⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4572,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u30 Z1109 30),Z6889,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u108 Z2256 108),(R (R Z7810 u104 104) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3233⟩,⟨⟨Z512,Z5162,Z512,Z512⟩,⟨(R u27 Z1377 27),Z7047,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2430,Z3420⟩,⟨⟨(R u30 Z687 30),Z6040,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1585 91),Z7232,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 (R u52 Z2660 52) 56),Z3810⟩,⟨⟨Z822,(R Z6320 u104 104),Z822,Z822⟩,⟨(R u101 Z1894 101),Z7474,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2934 121),Z4264⟩⟩,⟨⟨⟨Z343,Z4676,Z343,Z343⟩,⟨(R Z1147 u94 94),Z6920,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u108 Z2274 108),(R u56 Z3273 56)⟩,⟨⟨(R Z588 u44 44),Z5296,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1397 27),Z7081,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2465,Z3540⟩,⟨⟨(R Z720 u94 94),Z6082,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1642,(R Z7299 u104 104),Z1642,Z1642⟩,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨⟨Z905,Z6457,Z905,Z905⟩,⟨(R u37 Z1914 37),(R Z7545 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2976 121),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4440,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z964 91),(R Z6569 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u56 (R u8 Z2030 8) 56),(R Z7680 u119 119),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,Z3105⟩,⟨⟨(R u1 Z415 1),Z5040,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z6976,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,Z2348,Z3306⟩,⟨⟨Z639,Z5589,Z639,Z639⟩,⟨(R Z1496 u94 94),Z7142,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2561,Z3642⟩,⟨⟨Z761,Z6160,Z761,Z761⟩,⟨Z1736,(R Z7397 u119 119),Z1736,Z1736⟩,Z2817,Z4128⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4516,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 Z1069 85),Z6662,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2162,(R Z7773 u104 104),Z2162,Z2162⟩,Z3192⟩,⟨⟨Z485,Z5118,Z485,Z485⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7015 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2379,Z3375⟩,⟨⟨Z675,Z5752,Z675,Z675⟩,⟨(R u30 Z1526 30),Z7188,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u56 (R u52 Z2648 52) 56),Z3745⟩,⟨⟨(R u8 Z794 8),(R Z6261 u104 104),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z7448 u98 98),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R u56 Z2874 56),Z4200⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4596,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z6895,Z1114,Z1114⟩,⟨(R u108 Z2260 108),(R Z7840 u119 119),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u27 Z532 27),Z5177,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1381 91),(R Z7060 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2435,Z3441⟩,⟨⟨(R u30 Z691 30),Z6054,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1592 91),(R (R Z7255 u98 98) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 (R u52 Z2664 52) 56),Z3830⟩,⟨⟨(R Z827 u72 72),Z6340,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1899 101),Z7487,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2939 121),Z4284⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4700,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),Z6934,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2285 37),Z3277⟩,⟨⟨(R u68 Z593 68),Z5403,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1401 27),Z7092,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2473 108),Z3591⟩,⟨⟨Z724,(R Z6094 u119 119),Z724,Z724⟩,⟨Z1652,Z7317,Z1652,Z1652⟩,Z2760,Z3882⟩,⟨⟨Z909,(R Z6464 u104 104),Z909,Z909⟩,⟨(R u101 Z1941 101),(R (R Z7644 u98 98) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2980 121),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),(R Z6596 u119 119),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R (R Z7733 u98 98) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z441 65),Z5077,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),(R (R Z6993 u98 98) u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2354,(R Z3314 u120 120)⟩,⟨⟨Z647,Z5610,Z647,Z647⟩,⟨(R u30 Z1504 30),(R Z7149 u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R (R Z2590 u98 98) u116 116),Z3661⟩,⟨⟨Z773,Z6185,Z773,Z773⟩,⟨Z1786,(R Z7403 u104 104),Z1786,Z1786⟩,(R u56 Z2862 56),Z4144⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4532,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6701 u119 119),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2194 u44 44),Z7788,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3201⟩,⟨⟨Z498,Z5127,Z498,Z498⟩,⟨Z1331,(R Z7029 u119 119),Z1331,Z1331⟩,Z2388,Z3382⟩,⟨⟨(R u30 Z679 30),Z5854,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1559 27),(R Z7194 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 (R u52 Z2652 52) 56),Z3750⟩,⟨⟨Z800,Z6296,Z800,Z800⟩,⟨(R u37 Z1879 37),(R Z7453 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 (R u52 Z2878 52) 56),Z4228⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4624,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z6901,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2266 108),Z3264⟩,⟨⟨(R u91 Z550 91),Z5191,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z7068,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2444,Z3447⟩,⟨⟨Z702,Z6066,Z702,Z702⟩,⟨Z1606,(R Z7269 u104 104),Z1606,Z1606⟩,Z2700,Z3854⟩,⟨⟨(R u65 Z859 65),Z6354,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1906 37),Z7509,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u121 Z2944 121),Z4304⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4728,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1180,Z6940,Z1180,Z1180⟩,(R u101 Z2310 101),(R u56 Z3281 56)⟩,⟨⟨(R u68 Z602 68),Z5433,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1422 91),(R Z7110 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),Z3604⟩,⟨⟨Z734,Z6110,Z734,Z734⟩,⟨(R Z1656 u94 94),Z7337,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u56 Z2768 56),Z3886⟩,⟨⟨Z918,Z6474,Z918,Z918⟩,⟨(R u37 Z1961 37),(R Z7652 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4476,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,(R Z6609 u104 104),Z1016,Z1016⟩,⟨Z2122,(R (R (R Z7746 u98 98) u104 104) u119 119),Z2122,Z2122⟩,(R u121 Z3150 121)⟩,⟨⟨Z459,Z5089,Z459,Z459⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7000 u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2361,Z3319⟩,⟨⟨(R Z666 u69 69),Z5623,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1510 30),Z7162,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2594,Z3668⟩,⟨⟨Z777,(R Z6204 u104 104),Z777,Z777⟩,⟨Z1814,(R Z7424 u98 98),Z1814,Z1814⟩,(R u56 (R u52 Z2866 52) 56),Z4160⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4552,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6710 u119 119),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2205 108),(R Z7805 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z507 u66 66),Z5143,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1356 u94 94),Z7037,(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2404,Z3390⟩,⟨⟨(R u30 Z683 30),Z6030,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1570 27),(R Z7207 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2656 52),Z3760⟩,⟨⟨Z813,(R Z6310 u98 98),Z813,Z813⟩,⟨(R u101 Z1889 101),(R Z7463 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2930 121),Z4248⟩⟩,⟨⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1133,Z6911,Z1133,Z1133⟩,(R u108 Z2270 108),(R u56 Z3269 56)⟩,⟨⟨(R u91 Z558 91),Z5220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),(R Z7074 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2458 u44 44),Z3488⟩,⟨⟨Z710,(R Z6071 u104 104),Z710,Z710⟩,⟨Z1626,(R Z7290 u119 119),Z1626,Z1626⟩,(R u101 Z2732 101),Z3861⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6372 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1910 37),(R Z7540 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u57 Z2950 57),Z4320⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4935,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1199 u119 119),Z6947,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u101 Z2317 101),Z3291⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z5457,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1426 91),(R Z7116 u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2537,Z3619⟩,⟨⟨Z752,Z6122,Z752,Z752⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7362 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2801 u120 120),Z4080⟩,⟨⟨Z927,(R Z6488 u119 119),Z927,Z927⟩,⟨(R u37 Z1972 37),(R Z7661 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22240 ok22240)
