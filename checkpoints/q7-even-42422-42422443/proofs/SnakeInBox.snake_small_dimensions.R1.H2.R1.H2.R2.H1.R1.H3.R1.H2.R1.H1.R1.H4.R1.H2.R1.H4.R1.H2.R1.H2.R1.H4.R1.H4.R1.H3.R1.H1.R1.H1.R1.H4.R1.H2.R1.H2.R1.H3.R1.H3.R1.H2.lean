import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700928) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 131954482987054) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695649) (lf 1135039062526099552) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547845) (lf 9445732839631948070920) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 131956428505155) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832738501) (lf 1112485875721568288) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 8781496943784004911136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404369013426501156891) (lf 3162479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 7084252369413516525592) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 1153057306910392380) (lf 14430150809) (lf 14430150809)) (node (lf 16443547861) (lf 882808886426894396) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293663) (lf 131954482806808) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 1117024660258488360) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 1071978764487606323) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 1153042459476590672) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 878307492936286266) (lf 7315365933) (lf 7315365933)) (node (lf 1613893) (lf 720650715156185096) (lf 1613893) (lf 1613893)) (node (lf 8121016393) (lf 792718202181648410) (lf 8121016393) (lf 8121016393))) (node (node (lf 98966516727954) (lf 3211591) (lf 98966516727954) (lf 98966516727954)) (node (lf 8855301943827497320592) (lf 139654084452478) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513262256791076936) (lf 1112518861070893088) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762097385646) (lf 999887084515360800) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129505521691) (lf 3539321) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 8486258964412544385052) (lf 16711622809) (lf 16711622809)) (node (lf 16711753881) (lf 1071964475467087940) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 1153024867290447932) (lf 16712114361) (lf 16712114361))) (node (node (lf 106113677910161) (lf 131951864864796) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592315) (lf 8412616113201252728878) (lf 4362592315) (lf 4362592315)) (node (lf 140202699514015) (lf 6493974564656153624584) (lf 140202699514015) (lf 140202699514015)) (lf 115457138711704186634616894))) (node (node (node (lf 9740205152083657170948) (lf 3490077) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11142328850567662002214) (lf 1035935129564659776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 98531217785703672605851654) (lf 98415418146824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992209000642732130) (lf 9445615755937240875034) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 14429642899) (lf 3391829) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 900812294115098664) (lf 1515701) (lf 1515701)) (node (lf 12544308438262509879364) (lf 1112510066051481648) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 8117414165925346115632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832378013) (lf 107212585435160) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 1080973872201269276) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 135805658841158) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 990899676335702084) (lf 17114816731) (lf 17114816731))) (node (node (lf 8265006124671624773776) (lf 1116999920575774750) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114325179) (lf 8486403099391829803072) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 9445525674049088651272) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841377))) (node (node (node (lf 17985536028) (lf 3391797) (lf 17985536028) (lf 17985536028)) (node (lf 16040452263) (lf 1008922877850550356) (lf 16040452263) (lf 16040452263)) (node (lf 647235) (lf 882803943590625306) (lf 647235) (lf 647235)) (node (lf 1639378441399468076) (lf 8781713113267584204826) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10805780631) (lf 3440993) (lf 10805780631) (lf 10805780631)) (node (lf 1515687) (lf 1026930675867746376) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 103359462211635) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 1153018270220599344) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 16107724944) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810909) (lf 1144046257217454108) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492372788973043740) (lf 135805658841168) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 129749620490310) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745435815) (lf 878304193461829676) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241696) (lf 1080990367828721736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 74772159971336) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969585)))) (node (node (node (node (lf 548871) (lf 9482761497348356702400) (lf 548871) (lf 548871)) (node (lf 101716705222793) (lf 878304193998700596) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 1117024664419237990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024071) (lf 6493974574551758274586) (lf 6913024071) (lf 6913024071))) (node (node (lf 1269907) (lf 3375425) (lf 1269907) (lf 1269907)) (node (lf 97318390276241) (lf 1144037463741677664) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 1112496870838009888) (lf 1695823) (lf 1695823)) (node (lf 13503584176538181550126) (lf 8117450185926272122912) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 8265006119719660945432) (lf 3825541145) (lf 3825541145)) (node (lf 16711868617) (lf 107757508788275) (lf 16711868617) (lf 16711868617)) (node (lf 1040503) (lf 8781532987974186729532) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 878288799225069596) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472877) (lf 7084387488397454164012) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 1112519965682810988) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 1071986461069115472) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 1548461) (lf 1008913531397734458) (lf 1548461) (lf 1548461)) (node (lf 11953940559313576148996) (lf 846751500763291656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8120999977) (lf 7231970438291049119770) (lf 8120999977) (lf 8120999977))) (node (node (lf 116560313417880) (lf 3162443) (lf 116560313417880) (lf 116560313417880)) (node (lf 434227) (lf 756690508969213980) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 1112492473865175088) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 8191345248612301635616) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665754) (lf 1080958479038251036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117010369560772760) (lf 5369282611) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 9445723861019995635772) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677893785) (lf 1144021518205829148) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341807) (lf 1080987067548958766) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 720650712538939400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887647))) (node (node (node (lf 92919001391241) (lf 3178785) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450159) (lf 1144021520621748288) (lf 1450159) (lf 1450159)) (node (lf 44535120453701) (lf 1062947927477813256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 1062934181703106586) (lf 1941739) (lf 1941739))) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443220149) (lf 837768496401563700) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1112518862144634928) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 882802288686039088) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 107213927612460) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 120958292295760) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 1153029265336959044) (lf 2072701) (lf 2072701))) (node (node (lf 15369347241) (lf 878307491728326696) (lf 15369347241) (lf 15369347241)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450596896) (lf 8117414143935113560072) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023611969))) (node (node (node (lf 11745353873) (lf 3522869) (lf 11745353873) (lf 11745353873)) (node (lf 35737416622125) (lf 1117009268907638868) (lf 35737416622125) (lf 35737416622125)) (node (lf 1486246157188972610) (lf 84667764465690) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057823949) (lf 792721500716531744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1319065) (lf 3539301) (lf 1319065) (lf 1319065)) (node (lf 1466535) (lf 1144024266179592264) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 990895278289027123) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1071953475720052784) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579287) (lf 878287699444989976) (lf 10671579287) (lf 10671579287)) (node (lf 95509714830349899919622172) (lf 1080990365010149406) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709890928797) (lf 140754065293392) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 1062970465587003462) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503581351) (lf 1026927928967725100) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 1144046260170244168) (lf 106115691421873) (lf 106115691421873)) (node (lf 1053968771944571074) (lf 1071931485487415304) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304358904001)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 15704899756) (lf 963877534721294388) (lf 15704899756) (lf 15704899756)) (node (lf 1597507) (lf 1144052859924365436) (lf 1597507) (lf 1597507)) (node (lf 135255904018658) (lf 720660608143589402) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 1135032463510175844) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 87966299349024) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 9445615759235775758368) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 1135039057694261272) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 990899676335603763) (lf 16711950549) (lf 16711950549)) (node (lf 2089207) (lf 999902477678067772) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225564) (lf 878304192388087836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 1080973873275011116) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664186958) (lf 7231817306008113594376) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9335178535360133824700) (lf 9445732885811436437596) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 1116999922454822970) (lf 15906250925) (lf 15906250925)) (node (lf 8412670172896167502018) (lf 882803942382665736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621351947657871400) (lf 8707709964190497603610) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 2080563219) (lf 3342667) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 864776900026302492) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 98418102419504) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 8707863089876363362336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10478164998020239958042) (lf 3359103) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001528627387) (lf 1080959578549895196) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376104027) (lf 135804450734150) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 9445795918614033694780) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454621) (lf 878307491057238046) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341871) (lf 9298023803242437673012) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 8781370829800298774536) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943))) (node (node (node (lf 756688309946753158) (lf 3326241) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819243183) (lf 1026930679290298440) (lf 12819243183) (lf 12819243183)) (node (lf 44535120453641) (lf 1153019920025387016) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925347) (lf 999883785980477466) (lf 1925347) (lf 1925347))) (node (node (lf 1261038684137005078) (lf 3195229) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466967) (lf 864793392700719162) (lf 466967) (lf 466967)) (node (lf 14832804051) (lf 1153018270220443696) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 8707746005082144538672) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550798358) (lf 107215269789760) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 135804584968272) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 9445723865418042146884) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15302230184) (lf 1008913530189774888) (lf 15302230184) (lf 15302230184)) (node (lf 35738222010417) (lf 1080980472223924296) (lf 35738222010417) (lf 35738222010417)) (node (lf 123710025212065) (lf 9445579717244617195528) (lf 123710025212065) (lf 123710025212065)) (lf 70926620958785))) (node (node (node (lf 113261375783046) (lf 3473719) (lf 113261375783046) (lf 113261375783046)) (node (lf 1369129474381430828) (lf 1026938375871692886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1925325) (lf 990890334647713818) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 8781442900588476366880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349897) (lf 3441003) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 1135030261064368224) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 999902483382517820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 8781641067768174051376) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841503) (lf 878300893584719896) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187757) (lf 8412616109902717845544) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053717661) (lf 1112518865097424988) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 1071978764487606342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663433) (lf 1135014320024813612) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744801) (lf 1144046260975550548) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564549) (lf 1062924286098538504) (lf 7852564549) (lf 7852564549)) (lf 141304224686305)))) (node (node (node (node (lf 4630585349) (lf 3358983) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 131954483036212) (lf 1417261) (lf 1417261)) (node (lf 811075) (lf 806229004821676040) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 9445453626350655242266) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12147990681) (lf 3260741) (lf 12147990681) (lf 12147990681)) (node (lf 132504104607889) (lf 1135033563021803622) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827023) (lf 1112510064977739808) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017742) (lf 1062937480237989920) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981886983952621714) (lf 3408249) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 1080950782456741916) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 1112511166905303108) (lf 16711852185) (lf 16711852185)) (node (lf 8658034805) (lf 990895278289190972) (lf 8658034805) (lf 8658034805))) (node (node (lf 123705863954589) (lf 963877533110681628) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401632412) (lf 1117024660526923820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025162911) (lf 8191047997842755108872) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726687))) (node (node (node (lf 9740205143286557491204) (lf 3490073) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 954870336271843392) (lf 61026184060967) (lf 61026184060967)) (node (lf 1026937276964839618) (lf 98415418064904) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 882790194729222170) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3260753) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 131951865495580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 98418102501424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 9445795903220870905888) (lf 958547) (lf 958547))) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 1080969474154692636) (lf 12819325083) (lf 12819325083)) (node (lf 8255135771) (lf 135805524607046) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 999906875724578884) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454609) (lf 1008913529518686238) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575583) (lf 1080969476167958586) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 792708306576998408) (lf 53332689952801) (lf 53332689952801)) (lf 9445881518900173848766))) (node (node (node (lf 900812294652559497) (lf 3457327) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040452263) (lf 1135017070347386952) (lf 16040452263) (lf 16040452263)) (node (lf 4899512329) (lf 1112477079225761818) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429613) (lf 8191345245313766752282) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780631) (lf 3162463) (lf 10805780631) (lf 10805780631)) (node (lf 516119) (lf 1116998270368809024) (lf 516119) (lf 516119)) (node (lf 1810645) (lf 1112496872717058108) (lf 1810645) (lf 1810645)) (node (lf 1859763) (lf 990888681219342384) (lf 1859763) (lf 1859763))) (node (node (lf 10805829787) (lf 123158389719136) (lf 10805829787) (lf 10805829787)) (node (lf 35738221912093) (lf 1080990364875931676) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556701) (lf 135805524607056) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 9445795923012080205892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 8486529204579442917448) (lf 70922862534705) (lf 70922862534705)) (node (lf 17248821469) (lf 8191237149027105013768) (lf 17248821469) (lf 17248821469)) (lf 141304359002361))) (node (node (node (lf 11879456905) (lf 3391803) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1135024766928781398) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794243) (lf 1112519960179884058) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 846764696245076000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 138554572406908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553951382) (lf 1112518862949941308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 8781713125362212110384) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749213) (lf 963877532842246168) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 9371846801737359360040) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344028) (lf 1153042462899437660) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 1153052355081388102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825541129) (lf 954870335063883822) (lf 3825541129) (lf 3825541129)) (node (lf 141300197728433) (lf 1144046261109768278) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789637) (lf 8707854069482969071624) (lf 15369789637) (lf 15369789637)) (lf 141303956250817))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171569856) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 1116999921649516590) (lf 12416589993) (lf 12416589993)) (node (lf 141300197630113) (lf 1144046261780856928) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 8781713103371979554824) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 131956429316192) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906480325) (lf 846764694902824992) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182222) (lf 9445579730438756728864) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10404369013426366930962) (lf 3211631) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 8264843990133075312664) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 107756837699635) (lf 15101255881) (lf 15101255881)) (node (lf 16443547829) (lf 8117450201319434911804) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342732825) (lf 1116999920173121560) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 6862999537914772619308) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690034775) (lf 1112519964743286878) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664527037) (lf 1062971565098647632) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3227913) (lf 4764917767) (lf 4764917767)) (node (lf 1450157) (lf 900827140340645946) (lf 1450157) (lf 1450157)) (node (lf 55531042054213) (lf 1112477078017802248) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016361) (lf 8117360110635189665818) (lf 8121016361) (lf 8121016361))) (node (node (lf 116558702772370) (lf 3227975) (lf 116558702772370) (lf 116558702772370)) (node (lf 8855301943827497287824) (lf 1135043458626453624) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 184723389923400) (lf 1153057305031344160) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372022478413690945710) (lf 1062937480238071840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 9150449853405299277976) (lf 1080956280014962716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227720) (lf 1112519962998456388) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018041) (lf 8191345264005464424508) (lf 17249018041) (lf 17249018041))) (node (node (lf 123705863954577) (lf 131954482839580) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592303) (lf 8486403089496225153070) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 6936696422425988169736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967))) (node (node (node (lf 84122371432583) (lf 3408159) (lf 84122371432583) (lf 84122371432583)) (node (lf 1360147564766552102) (lf 131954483134528) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 98531217821732469624815622) (lf 74774777298952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 84667764621338) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 3490133) (lf 10671546503) (lf 10671546503)) (node (lf 16443187381) (lf 131952670801960) (lf 16443187381) (lf 16443187381)) (node (lf 1531287651155091538) (lf 999895880608145456) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2023669) (lf 8191201142220318539824) (lf 2023669) (lf 2023669))) (node (node (lf 121508719763613) (lf 107212853870620) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 9150485866255372320796) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 140749501890630) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 999906875724660804) (lf 17114816699) (lf 17114816699))) (node (node (lf 8265006124671624741008) (lf 1135014319085289502) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819226783) (lf 1080973874617188416) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 7231970428395444469768) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841345))) (node (node (node (lf 147337511141380) (lf 3424565) (lf 147337511141380) (lf 147337511141380)) (node (lf 16040583343) (lf 1026937276360065108) (lf 16040583343) (lf 16040583343)) (node (lf 745551) (lf 1112496870435356698) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 6936768493214165762080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893321) (lf 3490145) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 1035937875122503752) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 103366106153020) (lf 14832804037) (lf 14832804037)) (node (lf 8121131093) (lf 990888681219424304) (lf 8121131093) (lf 8121131093))) (node (node (lf 12819112095) (lf 136352529252472) (lf 12819112095) (lf 12819112095)) (node (lf 68723570745373) (lf 8486276979910565527582) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492374438441811996) (lf 140746078945331) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672121417788) (lf 130849266335814) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11342766215) (lf 878307491996762156) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288176160) (lf 9150620998433449492552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6913040483) (lf 990866690986786824) (lf 6913040483) (lf 6913040483)) (lf 141304358969569)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 828759099802173576) (lf 878307492533633076) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595480224) (lf 1144046262183510118) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927751) (lf 6936696432321592819738) (lf 7449927751) (lf 7449927751))) (node (node (lf 1728659) (lf 3408193) (lf 1728659) (lf 1728659)) (node (lf 132503030833321) (lf 1035953271707844708) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465223) (lf 87965628260384) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 8191237162221244547104) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 9371846792941266337816) (lf 8120639529) (lf 8120639529)) (node (lf 14430052505) (lf 107764152664132) (lf 14430052505) (lf 14430052505)) (node (lf 974951) (lf 9445615774628938547260) (lf 974951) (lf 974951))) (node (node (lf 10625612834976808796184) (lf 878294296783290396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 9297996777246626889772) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701855) (lf 5903651732698609958920) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 1153051255569743952) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 1941677) (lf 1026927929907249210) (lf 1941677) (lf 1941677)) (node (lf 11953940565910645915652) (lf 846775145363636232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778593321) (lf 846761397039104026) (lf 6778593321) (lf 6778593321))) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 774704907478728732) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 882803945067020336) (lf 6107603027) (lf 6107603027)) (node (lf 141303419347121) (lf 8707854082677108604960) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 11585104751532957909018) (lf 9297933718055750565916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867253129368) (lf 12013142086) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 8707863105269526151228) (lf 8389615723) (lf 8389615723))) (node (node (lf 123705863938201) (lf 878294296917508126) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 8117288043145546956808) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887615))) (node (node (node (lf 110511187435657) (lf 3211553) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 954873085252239432) (lf 16040468655) (lf 16040468655)) (node (lf 4899528773) (lf 1112518859460280328) (lf 4899528773) (lf 4899528773)) (node (lf 16040943843) (lf 1071941381092065306) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 3490135) (lf 1253401) (lf 1253401)) (node (lf 2007221) (lf 864790094165835828) (lf 2007221) (lf 2007221)) (node (lf 14295916741) (lf 1071953475719815216) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 882802289357127728) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121435) (lf 107214061830190) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 1080981568782778396) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 120954265763920) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607277) (lf 8191345268403510935620) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15369412777) (lf 900827139132686376) (lf 15369412777) (lf 15369412777)) (node (lf 35738356260913) (lf 1117024661869101120) (lf 35738356260913) (lf 35738356260913)) (node (lf 12987084341976316379168) (lf 8191201120230085984264) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926889590881))) (node (node (node (lf 13892837521) (lf 3359031) (lf 13892837521) (lf 13892837521)) (node (lf 35737416622121) (lf 1135023667417153620) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695949) (lf 98416626106394) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 8117360113933724549152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416393353) (lf 3178857) (lf 12416393353) (lf 12416393353)) (node (lf 1466519) (lf 131955757809750) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 990895284127760444) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 1153018270220681264) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095707) (lf 878288798956634136) (lf 12819095707) (lf 12819095707)) (node (lf 95509714816837451367415836) (lf 1135039058096914462) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890863261) (lf 999920075568562268) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224768221) (lf 1071977664975962182) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15503515783) (lf 1035935128222482476) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 9372081006510169096264) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1152996279988043784) (lf 1876069) (lf 1876069)) (lf 141304224751857)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 128655344124076) (lf 1008913530995081268) (lf 128655344124076) (lf 128655344124076)) (node (lf 565315) (lf 135800021213210) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 8117288053041151606810) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12147957907) (lf 3178821) (lf 12147957907) (lf 12147957907)) (node (lf 106114751733905) (lf 1144039662764933220) (lf 106114751733905) (lf 106114751733905)) (node (lf 7449731143) (lf 98417028759584) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 87966299504672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 1144046256949018648) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 990899682174271556) (lf 15101239449) (lf 15101239449)) (node (lf 2023655) (lf 1062952873400778812) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516209176) (lf 878307490923020316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 1080987067414741036) (lf 139100905906333) (lf 139100905906333)) (node (lf 105784551419033653416149022) (lf 693629114103578632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 8781713149551467921500) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 1135014320964337722) (lf 130304812916909) (lf 130304812916909)) (node (lf 954875284611965122) (lf 882780301741817864) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621361843396739112) (lf 8781496940485470027802) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 5838725143) (lf 3178833) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 900805697045331996) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 96765009772592) (lf 14698586323) (lf 14698586323)) (node (lf 140753663541424) (lf 8781650066171335786528) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (node (lf 12685107355) (lf 7379535384781250838556) (lf 12685107355) (lf 12685107355)) (node (lf 6241869851) (lf 122057803939910) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 9445804925813288452156) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677861009) (lf 900827138461597726) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 9371846808334429126708) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 6936768480020026228744) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334))) (node (node (node (lf 900803498022609030) (lf 3457321) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131404458762415) (lf 1035937878545055816) (lf 131404458762415) (lf 131404458762415)) (node (lf 4899528713) (lf 1153057303420731400) (lf 4899528713) (lf 4899528713)) (node (lf 2056427) (lf 1062934181703188506) (lf 2056427) (lf 2056427))) (node (node (lf 1261038683667218440) (lf 3277149) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516147) (lf 1008908580776837178) (lf 516147) (lf 516147)) (node (lf 14295916741) (lf 1153019922709741616) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 8781532981377116962864) (lf 2056403) (lf 2056403))) (node (node (lf 10551960982613844549654) (lf 109964250185800) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738221977645) (lf 8486529180390187106332) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057749) (lf 129749620490291) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 8707863109667572662340) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15302295720) (lf 1026927928699289640) (lf 15302295720) (lf 15302295720)) (node (lf 35738221944865) (lf 9371900862525073948744) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248821471) (lf 882780298453483528) (lf 17248821471) (lf 17248821471)) (lf 14167680482238421467232))) (node (node (node (lf 113261375897744) (lf 3506487) (lf 113261375897744) (lf 113261375897744)) (node (lf 1369129474381414440) (lf 1035945575126450262) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695939) (lf 1062947928685772826) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 9445525687243228184608) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805780617) (lf 3539307) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 131956697333860) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 999902479355985980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 9445723854422925869104) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 878307490654584856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 8486403086197690269736) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053652125) (lf 1071977664975962163) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 1153043558988234822) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2751782921) (lf 878300895061114926) (lf 2751782921) (lf 2751782921)) (node (lf 106115557171377) (lf 1080987070233313366) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382426180) (lf 1071931485487497224) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304224686273)))) (node (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 1116999922052169780) (lf 4094042157) (lf 4094042157)) (node (lf 1614019) (lf 1112473779482869768) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 6936768489915630878746) (lf 8121016421) (lf 8121016421))) (node (node (lf 14295474329) (lf 3293509) (lf 14295474329) (lf 14295474329)) (node (lf 7084346957107568115856) (lf 1144040762276560998) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1958095) (lf 999887084515123232) (lf 1958095) (lf 1958095)) (node (lf 9372026984762366017710) (lf 1071944679626948640) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 9371657643955939688476) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 1062957276212330564) (lf 16711950537) (lf 16711950537)) (node (lf 8658034745) (lf 999902477678149692) (lf 8658034745) (lf 8658034745))) (node (node (lf 88521357598865) (lf 1008913529384468508) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298010295745849426076) (lf 1135039059036438572) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862815) (lf 8707556831907562078216) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726655))) (node (node (node (lf 9740205152082650513412) (lf 3522841) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123601455) (lf 963877535526600768) (lf 61027123601455) (lf 61027123601455)) (node (lf 56630687899719) (lf 74774777217032) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255283307) (lf 8117450182627737239578) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893319) (lf 3293521) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460663054386) (lf 1116978479159509020) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1744981) (lf 135801497845808) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 7231970450385677025328) (lf 958515) (lf 958515))) (node (node (lf 14832345243) (lf 3539327) (lf 14832345243) (lf 14832345243)) (node (lf 16845889723) (lf 7822320292945868685340) (lf 16845889723) (lf 16845889723)) (node (lf 14967087323) (lf 130849266253875) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 1062957271447289924) (lf 16980599003) (lf 16980599003))) (node (node (lf 7084274890716363292816) (lf 1026927928028200990) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114341567) (lf 9298023806540972556346) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 8117360100739585015816) (lf 70925010329633) (lf 70925010329633)) (lf 9408965512754617893054))) (node (node (node (lf 3020136453) (lf 3211569) (lf 3020136453) (lf 3020136453)) (node (lf 1564847) (lf 1144024264971190339) (lf 1564847) (lf 1564847)) (node (lf 5436416009) (lf 792718200235491354) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517284) (lf 8707854079378573721626) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268893321) (lf 3211615) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1135012668878323776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 103358791122995) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 999895880608301104) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 125357412974692) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 9150620974244193681436) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441861204) (lf 130849266335795) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 9445804930211334963268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 1080989268317077576) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101304993) (lf 8707745983091911983112) (lf 15101304993) (lf 15101304993)) (lf 141304359002353))) (node (node (node (lf 11879587985) (lf 3440955) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783081) (lf 1144031966183538774) (lf 106114751783081) (lf 106114751783081)) (node (lf 1925315) (lf 1153006175592538138) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 8117414157129253093408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 3260781) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 139654084034686) (lf 4362543157) (lf 4362543157)) (node (lf 15101255893) (lf 1071960072789655603) (lf 15101255893) (lf 15101255893)) (node (lf 16980549861) (lf 9445795912016963928112) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793629) (lf 1008913529116033048) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 1080987067146305576) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811278492) (lf 1153057309057876060) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224653533) (lf 999920069864292432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10920724719606218145800) (lf 1008913530592428078) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197728417) (lf 1080989269927690336) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081079493) (lf 8781641045777941495816) (lf 134706081079493) (lf 134706081079493)) (lf 141303956119745))))) (node (node (node (node (node (lf 548869) (lf 9482770506746634698944) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 1135014320159031342) (lf 11879653513) (lf 11879653513)) (node (lf 7121298999747529801888) (lf 1080990369707769956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 9445795890026731372552) (lf 1892455) (lf 1892455))) (node (node (lf 5570256915) (lf 3309885) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849681) (lf 1117015865977405536) (lf 132503030849681) (lf 132503030849681)) (node (lf 15906611405) (lf 1112492472791433248) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 882793492593016864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10404369013426501148690) (lf 3285391) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 8264916047727113371672) (lf 4362543129) (lf 4362543129)) (node (lf 16711950551) (lf 107764152582212) (lf 16711950551) (lf 16711950551)) (node (lf 16443416757) (lf 8191237177614407335996) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528777241) (lf 1135014318682636312) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472885) (lf 7084360466799689891884) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034719) (lf 1153057309192093790) (lf 53332690034719) (lf 53332690034719)) (node (lf 139104664395965) (lf 1071978764487606352) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 4765048839) (lf 4765048839)) (node (lf 12685025453) (lf 954870335869190202) (lf 12685025453) (lf 12685025453)) (node (lf 11953940565910847266882) (lf 806241099449761800) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912811049) (lf 8707655920994969059354) (lf 6912811049) (lf 6912811049))) (node (node (lf 116560313385106) (lf 3293511) (lf 116560313385106) (lf 116560313385106)) (node (lf 8855301943827363070096) (lf 1144050657881211000) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 184724396580942) (lf 846773490995847216) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 1071944679627030560) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 9150341751067296202780) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 1153029268759904324) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153058410315284664) (lf 8707854098070271393852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454623) (lf 1116999920441557020) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 1080973873409228846) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 7231844327605877866504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358985951))) (node (node (node (lf 92919001325703) (lf 3440927) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702695) (lf 1116999922857476160) (lf 11879702695) (lf 11879702695)) (node (lf 98531217821735768159698950) (lf 135798813491208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 990876586591436826) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 1548469) (lf 1008900884195442732) (lf 1548469) (lf 1548469)) (node (lf 1531287650685304900) (lf 999897535378866224) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056437) (lf 8781496952580097933360) (lf 2056437) (lf 2056437))) (node (node (lf 14832607389) (lf 107212988088350) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026797) (lf 9298059818845317169180) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 140754065293382) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 1062957271447371844) (lf 16846119099) (lf 16846119099))) (node (node (lf 8265006124671490523280) (lf 1144021518340046878) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325167) (lf 9371846814931498893376) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695248) (lf 846751501434454024) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70927023808609))) (node (node (node (lf 10671497351) (lf 3473717) (lf 10671497351) (lf 10671497351)) (node (lf 1450033) (lf 1035944475614822484) (lf 1450033) (lf 1450033)) (node (lf 876623) (lf 98416626024474) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 7231916398394055458848) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10805780617) (lf 3514795) (lf 10805780617) (lf 10805780617)) (node (lf 2023609) (lf 131954818285640) (lf 2023609) (lf 2023609)) (node (lf 16443482325) (lf 103362079621180) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 999895880608383024) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966595743) (lf 138551552508028) (lf 14966595743) (lf 14966595743)) (node (lf 95507501207548606221221916) (lf 9371846796239801221150) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053766813) (lf 140749501890640) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 140746078945350) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503532199) (lf 900827139401121836) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268019740704) (lf 9371981927318366765128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181475939) (lf 999873890375745544) (lf 7181475939) (lf 7181475939)) (lf 141304358969537)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12550791341) (lf 900827139937992756) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933327044768) (lf 1135043461646352504) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927719) (lf 7231844337501482516506) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 131956697751652) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376005711) (lf 98417028677664) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 8707745996286051516448) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 1080987066072563736) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 107760126132292) (lf 16711868569) (lf 16711868569)) (node (lf 974935) (lf 103359462293564) (lf 974935) (lf 974935))) (node (node (lf 10625756950164884652056) (lf 878296495806578716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 1080969475228434476) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364451415) (lf 6493947543058389352456) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345000124) (lf 1153052355081388112) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 1035935129162006586) (lf 15906349229) (lf 15906349229)) (node (lf 125907840344261) (lf 1112492471180820488) (lf 125907840344261) (lf 125907840344261)) (node (lf 8120770601) (lf 846761397710192666) (lf 8120770601) (lf 8120770601))) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 810733704497758236) (lf 417827) (lf 417827)) (node (lf 5704933395) (lf 1112496871911751728) (lf 5704933395) (lf 5704933395)) (node (lf 140753663541484) (lf 8781641058972081029152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51131384602653) (lf 3441021) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819341499) (lf 7379481341585722294300) (lf 12819341499) (lf 12819341499)) (node (lf 1117015867118911640) (lf 16576544838) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615707) (lf 8781650081564498575420) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677893777) (lf 878297595452440606) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 8191075019440519381000) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358756543))) (node (node (node (lf 110512261177481) (lf 3277089) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 963880284506996808) (lf 11879702695) (lf 11879702695)) (node (lf 40136939708425) (lf 1071955126732570632) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 1153006175592693786) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619768329) (lf 3539287) (lf 18143619768329) (lf 18143619768329)) (node (lf 466995) (lf 1008905282241953844) (lf 466995) (lf 466995)) (node (lf 1745107) (lf 1071955129416925232) (lf 1745107) (lf 1745107)) (node (lf 2056439) (lf 8117450194722365145136) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 107214464483380) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 9371909845535072895004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 135804450734160) (lf 1810525) (lf 1810525)) (node (lf 70926889607261) (lf 8707854102468317904964) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 15369412781) (lf 954870334661230632) (lf 15369412781) (lf 15369412781)) (node (lf 35738356162593) (lf 1135039060378615872) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 8707709954294892953608) (lf 15101321437) (lf 15101321437)) (lf 70926889590849))) (node (node (node (lf 95668115996806) (lf 3408183) (lf 95668115996806) (lf 95668115996806)) (node (lf 35737416605737) (lf 1144030866671910996) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679555) (lf 135800021450778) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 8191147090228696973344) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253513) (lf 3228009) (lf 1253513) (lf 1253513)) (node (lf 1564839) (lf 131956428898400) (lf 1564839) (lf 1564839)) (node (lf 52232641372183) (lf 1112510066856788028) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 8191345257408394657840) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579355) (lf 878294296514854936) (lf 14966579355) (lf 14966579355)) (node (lf 95509714830349899516968988) (lf 1144046257351671838) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218653) (lf 1112511168515915868) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768189) (lf 1153042459476590662) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1035923583082487942) (lf 131954482970668) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115691323553) (lf 1080987070099095636) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806341) (lf 990866690986868744) (lf 6778806341) (lf 6778806341)) (lf 141304224751841)))) (node (node (node (node (lf 13020315782) (lf 3514795) (lf 13020315782) (lf 13020315782)) (node (lf 15704998060) (lf 1026927929504596020) (lf 15704998060) (lf 15704998060)) (node (lf 581699) (lf 135802302988339) (lf 581699) (lf 581699)) (node (lf 135255434215590) (lf 8707583863400931000346) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 14295474323) (lf 3195205) (lf 14295474323) (lf 14295474323)) (node (lf 132504104607913) (lf 131956831969382) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449862223) (lf 135800424103968) (lf 7449862223) (lf 7449862223)) (node (lf 132507191861423) (lf 990879885126320160) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 1112510067393658948) (lf 16711852233) (lf 16711852233)) (node (lf 2023639) (lf 1071960072789737532) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631633) (lf 900827138327379996) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 9298167914032467279916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664121374) (lf 693629114774667272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 1144021520219095098) (lf 15906349229) (lf 15906349229)) (node (lf 1026932878649893058) (lf 1112496869227397128) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1621361843262521384) (lf 9445579727140221845530) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 5838659591) (lf 3211601) (lf 5838659591) (lf 5838659591)) (node (lf 1466515) (lf 1008892088102420508) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 135801497763888) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 9445732852826087604256) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 103914654638235) (lf 3408255) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845873339) (lf 1080966175619760156) (lf 16845873339) (lf 16845873339)) (node (lf 8255168603) (lf 135804584968262) (lf 8255168603) (lf 8255168603)) (node (lf 8255266875) (lf 107757508804676) (lf 8255266875) (lf 8255266875))) (node (node (lf 123705863905425) (lf 954870333990141982) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575611) (lf 1080987067951611956) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 7231916385199915925512) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302))) (node (node (node (lf 900812294115631238) (lf 3408175) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16040468655) (lf 131954818703432) (lf 16040468655) (lf 16040468655)) (node (lf 5436416069) (lf 720660606197432346) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 1071941381092147226) (lf 1941613) (lf 1941613))) (node (node (lf 10330428900450345598984) (lf 3293533) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417831) (lf 1008911879311720512) (lf 417831) (lf 417831)) (node (lf 14832804037) (lf 1153057306105086000) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 9445615768031868780592) (lf 2056371) (lf 2056371))) (node (node (lf 10551960982613777399830) (lf 116561319952468) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977629) (lf 1080989265364287516) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 129754385449040) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 8781650085962545086532) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15302295724) (lf 1035935127954047016) (lf 15302295724) (lf 15302295724)) (node (lf 70922862567473) (lf 9371909869724328706120) (lf 70922862567473) (lf 70922862567473)) (node (lf 15101321377) (lf 882780299124572168) (lf 15101321377) (lf 15101321377)) (lf 14167680482238421270592))) (node (node (node (lf 113261375897734) (lf 3522871) (lf 113261375897734) (lf 113261375897734)) (node (lf 106114751783085) (lf 131955758227542) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794255) (lf 1071941381091909658) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 7231970441589584003104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416458905) (lf 3178861) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 131956831551590) (lf 2023591) (lf 2023591)) (node (lf 14967038163) (lf 1112511166368432188) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 8781650074967428808752) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 900827138058944536) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 1080973873006575656) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 1071977669606621276) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 1071986461069115462) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825606697) (lf 878307492130979886) (lf 3825606697) (lf 3825606697)) (node (lf 106115557171361) (lf 1080990368768245846) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681093) (lf 1152996279988125704) (lf 130307497681093) (lf 130307497681093)) (lf 141304224555201)))) (node (node (node (node (lf 1105927) (lf 3424519) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 1135014320561684532) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728707) (lf 720650710592782344) (lf 1728707) (lf 1728707)) (node (lf 6913040457) (lf 7231916395095520575514) (lf 6913040457) (lf 6913040457))) (node (node (lf 14295670937) (lf 3342661) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827497320616) (lf 136355549569144) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53331750412361) (lf 1112511164489383968) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 1153009474127577120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 12416524441) (lf 7379454319987958022172) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 1112518863486812228) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 1062952873400860732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 106113677910169) (lf 1026927927893983260) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 1144046258291195948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612375) (lf 8781343808202534502408) (lf 140202699612375) (lf 140202699612375)) (lf 115457138711704186634747998))) (node (node (node (lf 79791760605869319544422404) (lf 3162395) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1360121175547961382) (lf 1008913531800387648) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 98531217821735768226848834) (lf 135798813409288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960547) (lf 8191237158922709663770) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429659287) (lf 3342673) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 1134992877669023772) (lf 12685090997) (lf 12685090997)) (node (lf 51132995625029) (lf 990888681219186736) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 846773491667009584) (lf 1007699) (lf 1007699))) (node (node (lf 121508719730843) (lf 3178881) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 8412616103305648078876) (lf 16845856923) (lf 16845856923)) (node (lf 14832853203) (lf 130853897093190) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 1071964470836248644) (lf 16980598971) (lf 16980598971))) (node (node (lf 8264866511433774596240) (lf 1035935127282958366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 8707655911099364409352) (lf 70925010313297) (lf 70925010313297)) (lf 2105473))) (node (node (node (lf 17985404932) (lf 3309873) (lf 17985404932) (lf 17985404932)) (node (lf 16040583343) (lf 1144024269602144328) (lf 16040583343) (lf 16040583343)) (node (lf 13490495625) (lf 806241100657721370) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 8781641055673546145818) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1253527) (lf 3318163) (lf 1253527) (lf 1253527)) (node (lf 1515699) (lf 1144019868133081152) (lf 1515699) (lf 1515699)) (node (lf 1745093) (lf 103366106071100) (lf 1745093) (lf 1745093)) (node (lf 2007157) (lf 1062946276331012144) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 126456924602470) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311901) (lf 1117024659453181980) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839366271999406669852) (lf 130853897093200) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 120952453726278) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 96716463925156082222497824) (lf 9150611991234194735176) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141302345474209) (lf 8781532959386884407304) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337))) (node (node (node (lf 97317584773257) (lf 3473723) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524493969) (lf 1026943873429831776) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925339) (lf 792721498770374688) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 8191201133424225517600) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 1144052853481914492) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 1112519962461585468) (lf 14430150857) (lf 14430150857)) (node (lf 16980549845) (lf 9445804919216218685488) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749209) (lf 1026927927625547800) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 1080989266169593896) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298154428528259072156) (lf 1062971569863491678) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653501) (lf 1062970465587003472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879653543) (lf 1026927929101942830) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 1080990369439334496) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 9445723832432693313544) (lf 16443613413) (lf 16443613413)) (lf 141303419248833))))) (node (node (node (node (node (lf 155655) (lf 9482770504547611443392) (lf 155655) (lf 155655)) (node (lf 12416524425) (lf 1144021519413788718) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595545776) (lf 1117024664285020260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927779) (lf 9445804897225986129928) (lf 7449927779) (lf 7449927779))) (node (node (lf 1237139) (lf 3350935) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 129757137707204) (lf 882803943993278496) (lf 129757137707204) (lf 129757137707204)) (node (lf 13503584176538449985582) (lf 882793493264105504) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 87421711769747) (lf 3309935) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 9297933715856727310360) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 135802839941188) (lf 15101255833) (lf 15101255833)) (node (lf 991351) (lf 8707746011679214305340) (lf 991351) (lf 991351))) (node (node (lf 53330676293661) (lf 1144021517937393688) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557073053) (lf 9297969755648862617644) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 1071986465699643500) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 1153043558988234832) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9666409167489918369799) (lf 3178765) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 15906250925) (lf 963877535123947578) (lf 15906250925) (lf 15906250925)) (node (lf 11953868501719538221060) (lf 1112485874110955528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121000009) (lf 9445525683944693301274) (lf 8121000009) (lf 8121000009))) (node (node (lf 116560313417874) (lf 3342663) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 184724396580936) (lf 846775148047990832) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192107185) (lf 1153009474127659040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569883) (lf 3375485) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 7379472334386467536924) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1117015867253227672) (lf 1153057307447263300) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 8781641074365243818044) (lf 2056315) (lf 2056315))) (node (node (lf 88521223381137) (lf 1135014318951071772) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523358271) (lf 9371846805035894243374) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 720650711867850760) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985919))) (node (node (node (lf 110511187370119) (lf 3490079) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243183) (lf 1135014321366990912) (lf 12819243183) (lf 12819243183)) (node (lf 1646665) (lf 990890333439754248) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 999883785980395546) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642887) (lf 3408215) (lf 14429642887) (lf 14429642887)) (node (lf 16443220149) (lf 131952939237420) (lf 16443220149) (lf 16443220149)) (node (lf 1531287651155091524) (lf 1062947930162167856) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2007267) (lf 9445579739234849751088) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853224602) (lf 107213659177000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026781) (lf 9371846795140289593372) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 120952453726259) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 1071964470836330564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12148121769) (lf 878296496611885096) (lf 12148121769) (lf 12148121769)) (node (lf 17114325151) (lf 1080987068756918336) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450695200) (lf 846751502105542664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023808577))) (node (node (node (lf 11745239175) (lf 3506485) (lf 11745239175) (lf 11745239175)) (node (lf 26941189365801) (lf 131955624009812) (lf 26941189365801) (lf 26941189365801)) (node (lf 876635) (lf 135800021368858) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 792721500045443104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12416458905) (lf 3539297) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 1117002668415320136) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 135802303152188) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 1062946276331094064) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365609119) (lf 139651064135806) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919687708) (lf 1080987066475216926) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 139103322218709) (lf 140746079264848) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 999920069864292422) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745419399) (lf 1008913530458210348) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228420168508112928) (lf 1117024662405972040) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15504023779) (lf 1062924286098456584) (lf 15504023779) (lf 15504023779)) (lf 141304358904033)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 12483674284) (lf 954870335466537012) (lf 12483674284) (lf 12483674284)) (node (lf 9445602263833815416992) (lf 1144050660901109880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6912794663) (lf 720660607472500762) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 1117018065000661092) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449747535) (lf 135800424022048) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 8781532972581023940640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 1080990364607496216) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 135802840023108) (lf 15101239497) (lf 15101239497)) (node (lf 2040055) (lf 990895278289109052) (lf 2040055) (lf 2040055))) (node (node (lf 87046201075363972919820312) (lf 878300893853155356) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100905971885) (lf 9298023798844391161900) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 6936669400828223897608) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 8781650099156684619868) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 131954483085370) (lf 12685025453) (lf 12685025453)) (node (lf 125908377215173) (lf 882780298319126536) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843396968520) (lf 8117414153830718210074) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 5838675991) (lf 3293515) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 837755302262030364) (lf 417811) (lf 417811)) (node (lf 6107619411) (lf 96761721282608) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 9445723845626832846880) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 7895990175650529263644) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 120958292295750) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9445732868219250393148) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863938193) (lf 878300893987373086) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228243487) (lf 1080969475765305396) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 8707583853505326350344) (lf 1843297) (lf 1843297)) (lf 140204578824415))) (node (node (node (lf 110512261243017) (lf 3293473) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 1008916280780783688) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416071) (lf 1112519958971924488) (lf 5436416071) (lf 5436416071)) (node (lf 1958123) (lf 990876586591518746) (lf 1958123) (lf 1958123))) (node (node (lf 1261025489527685128) (lf 3178845) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 516153) (lf 131953476108340) (lf 516153) (lf 516153)) (node (lf 121510330785989) (lf 1112519961656279088) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 8191237171017337569328) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 107214867136570) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 1080987066340999196) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 122057803939920) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 8781641078763290329156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12081004712) (lf 963877533915988008) (lf 12081004712) (lf 12081004712)) (node (lf 70922862583841) (lf 1144046259633373248) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345490653) (lf 8781496930589865377800) (lf 141302345490653) (lf 141302345490653)) (lf 70926889394241))) (node (node (node (lf 113260302041222) (lf 3424567) (lf 113260302041222) (lf 113260302041222)) (node (lf 1369121227842879528) (lf 1008923977362178134) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1794253) (lf 990876586591281178) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 8707655924293503942688) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1515673) (lf 3309929) (lf 1515673) (lf 1515673)) (node (lf 1564823) (lf 1117015862554853472) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 999902477677985843) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 8707854091473201627184) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966579351) (lf 878297595049787416) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187765) (lf 1080958479843557416) (lf 106115557187765) (lf 106115557187765)) (node (lf 121510330736797) (lf 1062970470351863900) (lf 121510330736797) (lf 121510330736797)) (node (lf 139105067180253) (lf 1062971565098647622) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1384489) (lf 1116999921515298860) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 1080990368634028116) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 999873890375827464) (lf 7315693637) (lf 7315693637)) (lf 141304224751809)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 15704998062) (lf 1035935128759353396) (lf 15704998062) (lf 15704998062)) (node (lf 680003) (lf 16576544819) (lf 680003) (lf 680003)) (node (lf 135255904018598) (lf 8781370839695903424538) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 14295670931) (lf 3227973) (lf 14295670931) (lf 14295670931)) (node (lf 132503030800529) (lf 1117019164512288870) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040845519) (lf 990879885126164512) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 999887084515278880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983818403986) (lf 3375481) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 999906881429028932) (lf 14295834777) (lf 14295834777)) (node (lf 2039929) (lf 1153024867290366012) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 954870333855924252) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 1080990365949673516) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862871) (lf 8117261021547782684680) (lf 140202833862871) (lf 140202833862871)) (lf 70927023824991))) (node (node (node (lf 9740061028098481635332) (lf 3424537) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 1026937276696404162) (lf 74771488727048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 882790194058133530) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3244369) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 1026906486611935260) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 96762392371248) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 8781713116566119088160) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682651) (lf 3441023) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001394393243) (lf 8265006121918684200988) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087579) (lf 129754385449030) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 990899676335620164) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454617) (lf 963877533244899358) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 1144046258828066868) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 792708305905909768) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230))) (node (node (node (lf 900812294652502150) (lf 3440943) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433767) (lf 1117002671837872200) (lf 1433767) (lf 1433767)) (node (lf 44535120437257) (lf 806232304564568090) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 1153006175592775706) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1261038684137005064) (lf 3342685) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 417815) (lf 131954281414720) (lf 417815) (lf 417815)) (node (lf 16443482325) (lf 882808893070671932) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 96762392526896) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 117660831580246) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 9150611967044938924060) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 129750358917200) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 8781713136357328388164) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125356406571176) (lf 131954482937896) (lf 125356406571176) (lf 125356406571176)) (node (lf 70922862567457) (lf 9371954905720602493000) (lf 70922862567457) (lf 70922862567457)) (node (lf 141302345490593) (lf 8117450172732132589576) (lf 141302345490593) (lf 141302345490593)) (lf 14167680481138641207360))) (node (node (node (lf 10805715081) (lf 3359035) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526737) (lf 1117010368419266646) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925327) (lf 1071955127940530202) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 846764695573987360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416393353) (lf 3195245) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 136355549151352) (lf 2023575) (lf 2023575)) (node (lf 14967038103) (lf 1062952878165819452) (lf 14967038103) (lf 14967038103)) (node (lf 16712114389) (lf 9445732861622180626480) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022470681) (lf 954870333587488792) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 9150485872852442087464) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265136760400524181660) (lf 1112519964609069148) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719069) (lf 1153051255569743942) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3288670217) (lf 900827139535339566) (lf 3288670217) (lf 3288670217)) (node (lf 106115557105825) (lf 9150621006130030886998) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676963) (lf 8191345235418162102280) (lf 15906676963) (lf 15906676963)) (lf 141303956250849)))) (node (node (node (node (lf 1543577607) (lf 3178761) (lf 1543577607) (lf 1543577607)) (node (lf 7315267629) (lf 1144021519816441908) (lf 7315267629) (lf 7315267629)) (node (lf 1859779) (lf 806232303356608520) (lf 1859779) (lf 1859779)) (node (lf 6913040425) (lf 792718201510559770) (lf 6913040425) (lf 6913040425))) (node (node (lf 14295670941) (lf 3162439) (lf 14295670941) (lf 14295670941)) (node (lf 8855234388183685070992) (lf 138554572824700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1513262256791076936) (lf 1062947929088426016) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 990879885126402080) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 33537319477275) (lf 3506553) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 8412471988117571960860) (lf 16711622825) (lf 16711622825)) (node (lf 16711950489) (lf 1071964470836232243) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 1071960072789819452) (lf 17249018101) (lf 17249018101))) (node (node (lf 123705863954585) (lf 1035935127148740636) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 9150422825756193669166) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 9445426594857286320136) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966))) (node (node (node (lf 9740205152083657170950) (lf 3195163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11142328850567662002214) (lf 1026927930309902400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 98530627489893313900199942) (lf 74772159815688) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255299691) (lf 8707745992987516633114) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546515) (lf 3375445) (lf 10671546515) (lf 10671546515)) (node (lf 12685090997) (lf 131951999713310) (lf 12685090997) (lf 12685090997)) (node (lf 64327672045637) (lf 990890336124108848) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007667) (lf 846773492338098224) (lf 1007667) (lf 1007667))) (node (node (lf 12684894365) (lf 3309953) (lf 12684894365) (lf 12684894365)) (node (lf 9224227824150620029082) (lf 8486403079600620503068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 130849870561350) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 1153029265336877124) (lf 17114816747) (lf 17114816747))) (node (node (lf 8265006124671624773784) (lf 131954482855966) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 1080987068354265146) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 8781442887394336833544) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841401))) (node (node (node (lf 17985536004) (lf 3375413) (lf 17985536004) (lf 17985536004)) (node (lf 1958063) (lf 963886881576763476) (lf 1958063) (lf 1958063)) (node (lf 13490487432) (lf 846761396367941658) (lf 13490487432) (lf 13490487432)) (node (lf 1639378441399517228) (lf 9445723842328297963546) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 88520954929289) (lf 3375457) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 1008916277358231624) (lf 1564857) (lf 1564857)) (node (lf 2007253) (lf 135802303070268) (lf 2007253) (lf 2007253)) (node (lf 8389599349) (lf 1071953475719970864) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829783) (lf 16107307075) (lf 10805829783) (lf 10805829783)) (node (lf 68723570810925) (lf 1135039057962696732) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441861148) (lf 130849870561360) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419772) (lf 122052099571782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6912598055) (lf 878300894926897196) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 9371972920119112007752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821409) (lf 9445615746041636225032) (lf 17248821409) (lf 17248821409)) (lf 141304359002305))) (node (node (node (lf 96767761850504) (lf 3506491) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030849705) (lf 1035951072684589152) (lf 132503030849705) (lf 132503030849705)) (node (lf 1053962173398220994) (lf 806241101060374560) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1957999) (lf 8707709967489032486944) (lf 1957999) (lf 1957999))) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 6346382606463792283672) (lf 3825639449) (lf 3825639449)) (node (lf 16711868629) (lf 1153024870713393212) (lf 16711868629) (lf 16711868629)) (node (lf 16980549813) (lf 882808885755805756) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793625) (lf 1035935126880305176) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 1080990365681238056) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976408625308) (lf 1112518865231642718) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224522429) (lf 1071977664975962192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11342766217) (lf 1035935128356700206) (lf 11342766217) (lf 11342766217)) (node (lf 141300197695665) (lf 1117024664016584800) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 8781650052977196253192) (lf 15906676933) (lf 15906676933)) (lf 9482770506747171700960))))))
set_option maxRecDepth 524288 in
private def p40648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc46e88fd08da197c32e87490bd605240b2816d1c1e03fc04084dd086e1424285880321e3028c1c180a4a1d71204245849d091e118c2d7847108de11ac7b48f6b0f5216a40a4816502da3a54722811d09ba43bc8758060a1df086410f90cb1db143ae41388291246249441e882101fe0204001800721d643b616280a4a1d7032c07680391bc543a685290a70916123c23185af08de11ac79e87a90b5205240b2816d1d0a38dc2df8f37023a439477f877f21cf13640a28578a1cb3cec238822100c2209c49190e3907a0404192825f042d21a6354869e8163040408180b110d2054a870c1650b51437e3d485a8a1bb1db43bc86daa1b703fc86cc0810029433611481d0a0ef23d447e892311ba20f44179076a193087c85bd0bd00bd4296853848b091a1274247846508c6429485b90cd2191435e07490d389ba028a866c01d090211c469a8f6f1ee23d9c6998029006200bc86690d3218a379485f80611e22005c4148925104200ec0f781f71db601ec12a90d5845e0a6a864c48108e23dbc7b88f67219a434c86290c91e2143163ad90c4a1a7046c0928e4721a303a426e90cf8112028a866c219043e3b6c865c255042143268648edb045e1aa403d8ac6a19301844138923107a432c0a481591c8e432407f50cb88d601bc03a8077046e3f646f250c98102431e07484dd027e028a862c221025e430e32f90c19f5e018285fc3f108020be285ecfaf0cbd42ee10f8fd8a1730ad400a425d84ba1a7a85bc48b091a42dc2df8e96a16f12047b350b581e2014a7ecc01703ee3f62859c25f00e942c608d90af89b215e2856c0cb0312015c0f78272a157097c03850a7a14e1214241848b1e6e122c2de8f3ea14f120c245848d214e3ce2854c8dd10b9429e2428483091616bc237846b214e1ea42d48f3702ca16fc74250a78916123c79e50a58916123479c50a38112056408950a182ca1692836c01b20d941c624090709f9312147e4509f82be058c17c509d8b7e129a2d5c8dd11f9169e2d584750b4d1a4623b847d0b491a2e348868b08fd405e38883c1202d1ede38887b6a137117421b5099863e082a84bc1251cd542562e8857a916322c42345093912a22d2848c01b00be1284847c831110e22f2846c12502463b02845c3bb080d410e415803b104724544114931a08624c2844c92511ed421e80d82b8a10b0eec3f4840c9c4704ac7114329855603ec194508385560ca2840c93312611c96387831f0e4941fe177840ca0fb06c4205507b835a102a83cd06b00bd41de02e800301fd22564928894a0eb3ee447a50739fce10a2838c4d5086541be7d88826a0db0174213906b9062221c44e506991b2248c459488f911e2244497506781da014a431c91d10c521de4998876a0cb04946c550638622082a830c1e50c29218607480a29027204c43082b8a0bf02cc25484f0a0bb1c442cb87b705de13e2811d0230571416e3878724a0b303cc02950118e1e404282bc4c90db5415637d86670f11414e07480a0a0a31c3c18f9010a09f0c5c1dd8295080d411604e8576918b410c4624fdfa08a0742434c2db1fbe211240bc81710d10ae615482b8a09b1c4439b87b2a0972464824c92b1181411e81c80d2a03b1c4c80e50458cce1e3a821c933122d24264098879064d214e4848852a08319b43c7503f911a246e48e891aa07b1bec3c6503b81aa40e640a891ea06f1cdc3c55035a0322462819c4d9014d40c614886b4a05f0634816c829124a212a815c817111d40a62f38602a027404c06a4837923a20da813c70f0dea40741708724a04b1c3c37c83150e49408e80f80d0921724ac41a481b9036242c36050219ffe20ca80fd019106940762f38614a037222c80cc92b10c1405e3a187b690d7206c43582da9f6b0b6c7da8832a02b12a47de8fa8a02720dc48e888ca0231bcc392500f8daa0be2806c7370db5402e2248c38a0131cdc3c482330f1920e606482f8902b205441c500785661c443a186daa00b03b402b500387524006397832785560c9a7ffc93311893ff639b87b49ff719241084ff98bb63fde0748ff5828207123c9c54102251e3e3c986c50f1d103e1d183e505b63ed4444440b881e0b7c2054c0d979630343e18c0e9fe705047f8c4e30aed3fbe0ae8fed8112044a7f5c7010c053fa618e820a87ff0ffc1f782f891df226c3188811902223ba7f3c8f91fcb245444b4fe3862e082c7f0c2ed080d13ce38684f28483090416d885790ae3f7e48e886e90b3242442c4fdd83ca185a7edc1e90bce184a7ecc05f04de3f5e414892510b53f0e2298fc29fab092c34e4fd3882617bc00c8428901f017c415880f112e10a27e8c5ef0cb93f3e030855f1f9b20b47e5c90511a53f26324847e9f8f0394050432f865e056c0884fc585961e327e1c02100753f0618c840c9f7f13bc7dec6c1118e3eee495890c9f73248c44f4fb785b6217c7dac93310d53ece10280549f4f0f1c39b8fa681bf037c17c4fb1924620f27d7c8fd11ba20ba7d6c5530dd21d82471c8e511c53eae1d082ab068a0c9a7d4c4a909dd3e9e388859b0fba1eda7d2c71303ca0be27d1c3c10e860cfa7d0c49b00e93e7e1d2818107c91a5e38886970c3307a430c4f9d9812187c5c04f9b8c3a2f9a7ccc1e50c253e5e27c80bd0a592fde385870d17ed2e7e1d083a3173d3e5617d834307bd) (ReplayFast.packedGroup 6 0x23d447e892311ba20f441780ff0006018a8a7c2c10149452e85f81c2a20307dc6f24e479c8e3c348a58e4704364404244914f0246444c0ac8e42a29f3d8487b8de0a29b11947ba90c51ed5452e7238f0d1c8e44040948e92a29307dc6f35147897615828a2c16d222d44fe89f816d0252048c707513f823604a409781231d2a445c70751018436391c2328061105e237447e865f1ec1220e4828882a1ff221c4184fcf82460182723d0ff029212342318fcf02ca05647889101227e391a8a1c25f22153f3e87f8149091e446c24684651f9e3c447898e7702da197c715907788c6047483b4fcf891e446c2468fcf1d2e4404887c8fd11ba20bc884510389b202a2426c90510993f3e247911b21fe05240b6910f1f9e440a42dc85b04e13f3e1e990ff0292123c88d84650252450c7e7865f228243147224fcf9ed216fc7e7514388ca450c8618e48a287118c030882f104e20a446e8923124a221441e884b06da03fc0c582b70102032c26c80a4a283118c89e88f4a20743fc0a48463220643cc89fc12320ed234649288d0a27b248c41e913b8202097c88651398c9e1a7a895c83d0a76052423190f304be4434080811b09b215da887c48f08ca118c7ba8e9b1c96197c08f9076a1ff123c88d910f091a122423290ff1e223c5c7898f150cbe447447d8f0f120a234c8958e77222643dc6e2512b891a3c4423185bf0abe046c09091071c5543fe247911b221e123424484652256444c87f8de7224644d68628de2a267097c03950ff891e123488d910f226a123c24490ff2266249441090f71ed2005c7e7849d04be01d400e913783ee00ea89ac489226644d488e90f71edd44d687b8f76a26743dc7ba512b891e446c887912aa263193c23f512f8ba616a2896c53b0b5144ae132848922420f4c87f892510b609c411b912980e6449e03a9125805201fa87fc46511ee197c87f51239bca37a46f5911d8a761ea488e5121891a123c24484651d3a3a5c74d90e10f523a5488fc53b223b173c2d4511b8432446c88c8f14a237086410e8f752233097c3278210a22b116c253510f88ca443c32f88fd11ba20bc47b892510b6122488a91112226371403090c50246046c6f18d93222f02243c95113805201dc0375111a22600a48888074a22b443c87bc01721ed444e132807f00e6444611b827107aa0f6c73b510f891e3dd478983d51e26122487f892510b609c411b8075001e00a46f3801700be20bc46e8885221e046c09781231ed21e4c724510f86d24436192910b8c9e085a87fc489105243fc0308029025201bc03b8e98a21304a40305107811244162a381129f9f118c0978fcea20311947b791011e21440e2328e991cee440610e865ea1ff20a447b84650cbe379c87ec01700bd43ee85488baa1ef119485b50ef8e2a1c442d650eb893a11842d7857b0af21ec425d906ca1d311bc23590db8e2a1c442d150bb88c611b486d50a781ee081c02b48ef91de10a25e8c07b173309540384b3b82ca42ca3d8cb3b214e122c246848f08ca16bc237846b173216f42df8f771ef235147b98d431d3a05942d485a5218a1ec427b8f1717a200c417c80f507ea04fc0df4bd188d601bc03a807b00ee08dc77090bb1bd52e6659d90a70916123424e848f08ca16bc237846b17323cec79c8f3d1e7e170c74281650b5216943d884f717a201bc03a807b00ee08dc7648dd3043e005c02f882f11ba23f442e865f0f9e09c25e8cd051a0e007401480311ba60be407a8bd11d9201ec1fe81c297a3005c10f805f105e20a446e892511fa208432f865d00761d542f581ef21d63bfa5cccb3b214e122c246849d091e11942d7847108de11ac2408f671ed23dac6988d2f21de3db42e18e9502ca16a42d287b109ee2f447878b9900c220bc41488dd124a23f442e88210cbe19743e785eb21d2007401480311bc60be487b90f9802e00ea87bc1ef21d70af40e950e988d601bc03a807b046e09c476c4b9989023da47b68bd11e1e16bc236811b21d2017c41788dd11fa197c32e87cb0bd603a426e81bf015210dc1fb83810a121ad45cc50e9802e378c852c2c501e613740544bd188de1d5432f88fd11ba20bc030811b02463fb47224b3ba14e4294874848116762f44245848f08ca118c2d7847108de11b423590eb1ed23dac87787a90b52168c0a4816502da3a540a38e45025241dc030865d104e13742f58923086e20f428580ff0102028a875c48b091e11942d7846f08d616fc87081650b521ea48628f74a1c3431474c4bd18916123c2d7846f08d63c3c78a85bf0f52438473b4b3b89161274247846508c643ac2df85af08de11ac59d8bd10236049487985a90f523fb47254bd188e211bc235806100ba005c5e887a90b52059474c8da7043e00a422e80ed1cce01e40294bd1a1ee3dd259dc5af08de11ac41788dd11fa2cec2ab812517a21ea42d490f382ca05b47074bd188e23dd487b865e967720bc46e88fd0b5e11c4237846b21e63a6c7ba83fb02ca16a42d290f70cbe19743a485530bd643e403d8bd109ba2cea5e8c5090d5e202259dcbd116761f840d3852ca1f311b40e1850b0a0210da87bc219043e3b7c87ac249042143ce2d7846f08d61ea42d490f302ca3a62879c46b08de16bc3d485a908e243cc10c821f02ca432c73350f388de11ac2d787a90b4616a44138923107a)) (q (ReplayFast.packedGroup 6 0x194436d512180c220bc46e88fd08ca3f42888c25f227144063d4912ea12b14ec84a50eb8bb215ea428c88710a1438624e847ea16714ec2e787a90aea168c38a84b109fe135c401840505ba0b8424e847f083e185412f86a2893b193432586da810b391c244821b010a42cc247848d093a45348708165222644d400b805f10522494410848904be01d400e845b226d43862329162a1bf059486f50b39ec21d6c7ae449d810a086c132848908c6123c8a690e107a604a4884882f104e20a446e8923124a217441e884b04e208dc24e90b3225205240b68d3f0b7e39148868100893b021424384210f624384414849d124a05244258d3ea1c311948708e949a7f0f4c0c8449d810a121c21087b11062221c45e84a710522494425882f11ba217410d8489222244841e9819304e209cc11b803500ea00a489a40858436391c042849d1a7e43ac7b087551eca17743a490e91e6a0504879c4e30afd43ae3a4848d1ede1d547b985dd028213642bf4d3f8e9214ec2e881410af5127610d8481093a34fc8758f609a7f086c232848d1ede34fc79c449d8902021410d8465093a3d8479a8d3f803634fa875cf3521d3006c858c4651a7f45cc02f449d8912123c69f849d1eea0594899449d9a7e174424481652226127408d80e9037934fe24785d1090211bc10d8e470e9212242308d3f1eea3cec0b28077003644746f3805f1eee115c417883107aa2374443885d110a22741388273084e10a411b81ef097617ac2bc811b109d34fe72385d108de1d2403b90b1093b122424785811c8e1d540b2912304361194030882f11ba23f442e88850cba17ac24e827104e634ee11b81ef109f11c40e982b722b20d9224ec21b00c220a44928821104e248c41e8831110e22f424485d108de05942d48e470eaa160424084710e920f441a483cb109e01d400e849d223a350c79f8457094e43ac09b8fa3042d127600b848f09023cf424e845703e200ea427c061104e248c41e8831110e22f441788dd10ba160411b826f03e2097c24ec48f090211bc0ba84631a7634fc79e80b108ae392c253813721d5021610d8489010a12748598f611d2644241e9882f11ba21741388273046e213c038802921cb07dc6f0484f9d26442441788dd08ca213a859c21b0912123474b8f6f07a6442441788dd10ba09c41398237216601c40149100a1c70c3c20250b388ca123474b9109105e2374427c8fd0cba17ac094826500fe45e42b7c41b08ba10d224ec0851c8e1d2429d849d1ec21d548598f64893b021410d82650912123c89f856f1d323dd41e9910910522494425884f00fe127489985c302920642427ce990436391c3a48029109d15be0428e470eaa438c24ed13f0a76086c7238749091212741e99109105e20a446e892510ba212c13882370ade01ca871ce470eaa021410d874904ca01fc014884f093942ce2e7856a909f0f4c89f853b09124424417882911ba249442e884b04e208dc03a856f829206442d7856b89b215d224ec48f22423a7474d90f31f9e173c413892322550216240821b08ca02148598f611d263cd48b99108810b021410d848908ca44fc24e8d2d1ec23a4c03083d3105e237447e885d0cba09c413985eb046e07bc039807102e205bc018914103a5127689f847104361224231848f093a3dd40309133104e05240b6892321c6392224ece470eaa1204237821b0e9215ac55c90e504ca12241e98ab108161ff43f48579156a168c24e84fd156515ae2b590e90ade391c3aa848f0902086c244846521ca0f4c8b89133029205c40b790c10cba17ac12f8071001e00c48a080a50196062c42788dd10ba09cc0f781d2a2830ac48a051718912119469e8061105e237447e885d0cba09c413985eb046e07bc039807102e205bc01881d322830b0417c50e5891e448474d90f3029245048b840858902086c04290b31ec23a4c0949178a167086c2468e971ede04a48bb40858902086c232913f010a45d47b0408584ca44fc042807f005211bc10d8e470e9212248598e9907a60184875882f10522374492885d109642ee1388191046e052403a50b3891e099489f807f0052120410d90bb216605240b690c10436119487240858902086c08d808522f23d842468f6ea2f311948bb9175a2ea3cd28bbc465091a3ce48bac06122e720bc46e88fd1fa145be4858f63092a3d7a485c48f091a3dc2042c11b04ca01fc01480330902153410d8e470912118c230916f1ec23a6479d83d300c220bc413882911ba248c492885d107a212c1388273046e01d40a4816d031606447248309093a03fc8368083010a1ba426180d31183242c460516f8236099403f8471043645bc85d811b0052120410d8465216605240b690c121cb43947e88e36a1cb11942318fd121c945c62328fd11d0942ce24490b2a2df099403f80290912118c2478e9300c20f4c417882711ba248c42e883d04e208dc03a814902da390c10b8325020142ee132807f0052122474d83d3221220bc41388dd1246217441e8271046e01d40a4816d2176392a8b6c5450c9a11fa8b5c1410aed45a6009847ea2cf032c05151658a8e045286fc5d721bd458e7b790c51ecd44d623291351bcd458639e8216a2bf1ea434f4ff389023fca8aec47f22b7107c36d5159864a085a8abc319080945562d9855ea2a70c5c203515188c6) (q (ReplayFast.packedGroup 6 0x4a40918e1090eb0b6c4488874907f249441f411f823e049c0968e10823f3a7c08f8e4e9f47194410b4e7b85f200c412b807491fb151c0b688fc9c5f39ec08e812b1c5d39ee73d81251c15384e4108829924a20a26b3c829124a20846a54d5f883a11fa21ac41b0869356e78187531e15352e00b890c99bf085c482c2b31f45234e51e8a490f8a291244cc8d3120a226247ec11311ef003c037485d824604bc72c485b82b2445a42bc01703ee017c7eb8272909f3f5c138483d84b60be23d5c02900a109763d5825c867f0acc1df833e8c9b04a4326483184be3e82326c12f0246384a230c6d10c9a185435142c38b82157a058c2b3067d020e1e9827080830104245808301623c74161811b091612242488f1b02ca444c6e3821f002e43dc02f87491062221c44e84611e3204948838e2c88c3122c24484911e3605948898dc709263c7c6738ce308c2174429d84cf0af23c0425d88f68587010424580b101063c74245848909223c6c0b291131b8e008410f801700c220a4492882108a644da0f8c0e5037902c604180410922122c05881f1029205940ac8e511ac6048c2318061048744f441341f18082020c05884910916122488981f10236090c1618123222e3652121c243025e3dea121c11b024604bc12142c382360b0c09191171ca10b0e4278489223a20f4161484f8236048c88b8e52907b358c3aa90f687970b040e742c38236048c42d41f18912020c8898041091602c46b1849108ca07c46f78df1058643146f642c38912444c232911d1bea1d5486141f18082020c0588d63002e0184414892510422432058c4930922122c2328f891f0a05948628f7f0162046c09188568163119424584931f12087424484911f0a05948898df3002e017c41788dd11fa19742f58829124a20844138923107a221442e90f70eaa3e348628f7f223e1e943d6853b0ba216943a48d611aba02c41388273046e07bc03a8031005e074c42782f9058615d489584b10db502c6248849309163e142e880211ab6357c0ba846307920f441a483cb19be02c40f88037019605040df4cdf9caa04dc42b490d83ee3f0a041c0410916020c73c84911e36243408d811d025638b48a28f18921b010424580831e3a087c2498f1f09223c6c2318061104e248c41e90e9029205b489d8e2c9097243436044438112029a121d1071c9d020e22180410922122c23280831ef643147c140838082122c221884b07a6124c13284890486010424584431096124c232821d1ace05240b680830eb6337a041cd4b1a8e020c7274d678082122c24984431ace43a6132848904be44a2423c8e5108d359e23290c51efd212e2328ea3218a3a7a221c0411096110a42dd1171cad215e88b8e54909716bc42d85cf09160994244885707a6086c094884b2211216e248848b04ca12247c18ea1043e04a41e99121109720bc41488dd124a21744258271032208dc0a4912888870104221885a9ac7086488c48f7889a109a42dc85b0922122c2328f871f06087c3aa90bd2241216e249848b04ca122429d885707a6216c121cd531aae086c884882f11ba21741388237048644a242dc4930916119410e885b029205b447b875519bf443c32f48f79ace358c0418e5690b708741e982650926122c2448465225216a411b8cdf0eaa197c47b892510b5337e7c68d650d26337a42bc4651d463a9c10e87550cbe23f446e882f00c2046c09191451c21110e02084930922122c24484431aa63e0c6ab8f891d464474121c14902da394c041c11f07a6118c10d9109105e209c41488dd1246249442e883d109609c413980ff0202062c0ed83a901060c2416d88570485110e232821d0886197c47e88dd105e010487491218922122c8848ea0a1d3010410e84650886197c47e88dd105e43a42458489223a05240b691091c22048c8a850e98926122c8848ea49a7717ac32e44438082110c3a4821d0922122c2328d3b1d4204a4884882f11ba23f432e85eb22423d0c83bc41b09c610e269dc53b0ad5110e240821d0922122c2218f4322663a82221c48108de124c24584891a761ea488e85a3029205b4274821d09161194231846121d23a1c71c83d30252442483b882f1062209c32e88dd110e248c42e88a7107a09cc07f861f0c56001c22150e9843a43a269dc21d08ca3a941e98129221220bc46e88fd10ba221432e827104e617ac69d5139803617bc40751358aba446e46888b49c8f05b4883408591ee249445a4041810a3c34247848d1e22010478a911b0912391c0b291131b8a005c02f8829124a20840fb8fd908b600ec859c237003a3e82858c23704e1391e7878f1308ca118c73b85bf02560184417883111ba221c47e88bd11ae1974253855d0bd6111c25d84231dfe10de20d843680830214786848d1e2217340204cdf84be193c10b91290d3e05b47d14041810a3c342468f110a76123c78a911b19ba337c7898e470e92099424480412166133c8588efe899f120426750b18912123478881652226371400b90b0a1673c5c78682651cee102c1ed85c30d6a2f1a020c53b0912119486f911d1cee05240b8816d1c5642cc83b84811fa23bfa01fc041000200fa899c129224141ce7e885ef20e5133e20d84cf0ae944be1928364a1c320b44268192899f138426790e091932474464512b883e194423f51238ca6) (ReplayFast.packedGroup 6 0x46de05f80c3002946d62ed857aa3671d4c33051b189ba10ca8d7c45d086546ae3a9865ea34f111c838518f889a109a8bcc0f300b1437e2c78f1a91e714cc2988e2d11e63c6a7f9c02d00a13e5620181c0926704cc7f642438baa16920f8c1f11e323c7486f8f9508c624cc0b281591e3638b424a81251e3e01840ac8e2d0292090a499c9331f2b3c7486f81f11e323e540a4816502b23c6c7168531024a3fcc4138060a1bf087c8bc8ebe9fe707c478c81251e3a3ec48c781010c720c948a18f1e9f2b07c478c8f1d234e3afc10f8f9521fa371c889802900ee126424d806d1e363c7c78682370a6218e420a8871120e182c3424f959e3a07c478c91a71d7e20ac41190df234e3afc31c88271f2a444c6e3882b10463fca7cac4991e363c342988f94a34f24fc03d8f1f22f2469c8d58063023604947168fed08ea46b61248072a35701ec00b8dc7235300a48b151a78c7243fc124807309323c3478d84150a6222c28bcc07b123a45e28d2c5330201468e0448014a343220449d50e9843e43a475f4861897621828cfc133219d46760168014a33717e430086daa333241c342518f9f6214cc8c780fea32f12ec2ae51959f6214cc081918f801621ba89ec60b088144ee3428907114944e64408326a23b005c02e511181ca01420f8c1f12222059478d84911e1944460f889339266010475f50f3843e43f2874c219219542be06c80e705f124fe03d82550d0f126c03941f199c6339c49f81f10d0e43f46e3807701ca1eac0ff909f062e3fe2343c1f1127e056471681651e3614dc0a085db1e3a1a1c31c8f1f04be442c19f87450e7a42ba343c82f0b56209c437865f08261d247808209890243ca0f8c5db127e050410490fd1b8e01dc0f84209841224fc0a08f1d1056208c34390df9e3e126c8898dc71fe7352c7864687905e16ac87f854d02ea18e432f865d0e921b9c34382371fe61e4c2a0800f0af611ac03a4687920e42a4138826f0d0e0e9c18187c30e520f8482fc88f0ec13fce71682371fe63c6c29b88b1082a3c327f9c53b093216a484a890508e2085a7d4c4e309023fcc27084391f3714f429f85f90db53e5e1e488569f2b10544374933891201ec0398255126524fe78e8219043e3afc10490cb12673c7c2498f0c91df104c47744618d9a1182407c01b101d24ae38a8f96910f122c4434929891644f2492c48b2275248e2099138923b088c8c7425d8936097248ac49b21bd244e386905e884f104c213442b882610aa212c413084910a6209842886570aac19544ef8e1a13ba488c70d1f511c76383871c89e31c3427847a18e121e823cec7090f391e7e384879e888b1054222443d882a10f2220c4150881243e30d8f9a85770aa415d443f882a10fa485c3a11f29216e099885a9203239487448fd89364442479c49911f92396245890a9123125c88e48819122220241dc891107522ae48e88aa903b247440e480d923a2032439c92510e5232e47288ca91872394461484191ca2102425c92b109523c6495892890f324ac43c40279266009a46ec8dd127d221646e8884801b245400648ed922a23b2451c915114521be491886e9017248c40548d992462402457c92311b11b0648986c0915b244436048ab921e1b02320c8f30c8122a6478864088d322b42344873915611a2438c8af08d121be454846885b721cc16d486d90e20b6a40ec86f05b5206643682da804f2064013480d903a009a006c80d0019202e405800ca2df104c22c85ef003245ba84dc41b2135418638990609ffb1c447fe504f8fd2413a7edc7131fb53f763898fdc9fa711647e947b38e221eca3ddc7110f751ed638887b48973107425c4433883610ca3dcc7110f71185638986148c331c4c30c46118e2618427ccc7131f31184e38986128c2f1c4c30b45e9883e17a2218c41b086110e620d843889f31c5427c44e18836138288fc49b223d464e3f59050a32308ac7fd4bf78e0e2fda8c7c07b0492056403984770421463625d857684130824786518b844608428c4c2f901ce461e16080a0a30b2254410518384460742270c48109c2180421c51778bb6225a883c53f220d458e0728ff1840a014244bc4811fe1082675f889719ce338c0a0820180f603943d582090402427c8bb81ba912f3c746738ce322c6225c08d918180f6176c7fc80e909b20ff40de909f00620934038917f88d611d42bb48979b8e3c042268021112d45f612682f8920f23744835179843245e28b1d1631fef1774201807b1fed41de2409076a2f7088c8bcc249041e084423b8653067e01ca850c4990a76174485051638282120420d91629733126c5cc5177a13e01ec1f6827b05f200bc03651758902106c26a845d086545ce39e8214805b00ac01651638bb613542bf85770a7e1e2c37d8438805b00b417c489f8c721a1a44bc01b082a17bc214889711262454491882b113e018c8b18440a2e3432c356516f88523f9e7f3865ca2c7086430590cb1e3d4546224801b229b44fc2514887802e4532412c8871049453689f913aa28b04dc3c951418d5a2b9289fc8b51052017289ec44f094544ee22884a2a26f1bec3c55071883641c2865c64f219544ce231912b8eb6157a890c02121f13eee16d86c11f7621b288fc03104c201c2887c319014144260b482f8a20f14f436d50e9a2de12442498f84a187)))) (q (q (ReplayFast.packedGroup 6 0x3f947e9414b8296371c00b80df1cf2476c095805d1056208c0fc800f003a3c3422980390196137492d41f98296106c8d1414ba1d2499c8fe8f011b8e1164874926723fa3c048ed854d01be051c6e380171cf204ac02e882d1f9620ac7f28823104e3ee47d88427156612ec03f8f0d0042448401c81f303f203340a55267a3b6371c9338f01002e037c73c812b00ba20ac7f28fd31e39499e6e3926708a63c32933c0df1cf2476c09584dd0a9a051c8748ab300fe10cc2388b4124cb0a148c551db9b8e43a48ed8f0ca4c7053429b80fea3b7114c8ed525d8bb215d28edcf1920e23c0478c8ce319ce476c716854124ba046c26c80891fda028c08b80a702d605a407782cb05f200c400a841d083e11b436d873d0af949760108415002e41b402e84bb1056208c01c80cb2491476e78c80df1cf2047400b805d10563f9421485eb1046209c7dc8021246a352c89e8f1d1d7e3c7c24291daa29f03bc8a750e9a1d2371c92e845ea4c311cc00a525f805e00c417c525d802e037c73c812b00ba20b47e5882b1046209c7dc8fb1088e3c3401091211a9600e418481f31d7e032c06684dd0296022492dc0a50582339c671925908360054017803105f205ac19c8118a4b311bc2a5854924af466c21c510982d644220a5c0cb01be39e4095854d19c2339471681470a66028c007808101fe05240a5814d02fe21d478d855d119a126448880752456095478f50e9a1d23c32456c8c31159493e8e2847ea1d3371c8748f190d12117a874cf1901be39e46718ce721d2046c08e8e2d0a8202247f684d902d605a405180ef0a3a0be42bb803108da0052874cf1d1e32005c02e90e9249d495625484ef0986412446350e9888e00844138fb9105e16ac6718ce70836120483b85eb09c217e488392531e361244220860b1e3e43a424d865d0c6e11fa929d0770bf2138488384810836136424c85cd08fe15d439c919b011648ea928c23103a1493e91c8f00a49b21d4466524b81da433a924c13b219d491e08d811d248638b2922c0db05f1490e044924189b248fe07680a2a47b107c904523b89ea12e291cc44b246948de242878109ca15f291ac01b0bde48ce914805c8ab716cc2ad51e1843207420f8c0a10e0a028a06fc1f101e647840f8807701be338c67387ab00ee00a410381ff213e01b40dd81bd076e177c203523182ca1264889522f80ee126c88f909f222548b603b80292157126c8554bd189362f42915c4930c1610f2914d06b0851471632386450db5437e242922891e7191c32291d883e3437c6e381f1238a23cc8318f0ca44b189c59250639b8e3afc00b84531a962084414889521fa47f478090630bd610a246dc87311b523ce03d8f1903e2338c6738f0d0042114c4798f1f127e0954353911f213e0ff411882a0a407106c241847e91e7105406f807b11e6124c30584411142480c43951c59e1a371c86f91e11d7e47140f88485002e352c4108829112a4894780842921fa17ac10c8649241648a633b867b244f1dec3595225a1be41c2911c54b067a045a910c2270ced47f624191fca38b07c424280df19c6339c22c8f010bb645dc26a857f0a7e14f421887812389487e324822b23223f2410a825b0a7e02c290ec22b03a1486e10c864923223f2412d8215243314fc2a080b0a42f43f470990f8a42b19241138210a42703d40e252118076483e0f781d0a40b12142fe85f72409418e10c919104ae075483181d0885f120c2fa85fb085e441c2be866508fd48362a486daa417097c8c85209890a19cc6afc7810ede441c6af86daa40f05644995205a20e15ec2bb876f20ad47368e68d4aa40707c431b822721e9470e8e1805ca3b7190c11891daa1bf437c22f51cd9c2643f28e1c82b104600e286fc1f116c7120c2ff91ec915708ac33b46898bfe41da06fd1c3005248147868f1f0926470c03b802924063c0400d80df0236018c07988271f7220bc48381f119c6339c1159191046e095c8e68053040e111c84f86172226182c24c843d16c6437c34448a9915622a2902c49b04be4802901c1f12382470a8fec5ff0869470e0f8822b2385479e3a48672a3bf17fc21c51c3a3863c048fe8f0d03e2371c8ef91e71d7d47f68e191fd1e011eee39b87baa40301c40ca8074a3fb3c7c8fe8f0ca3ff0f043a187baa3fb037c08d8dc7002e018c4138fb923f70084226913d892644f28fcc84b106947de2f38612a3eb11ac23b8676a3bf01ec8ef51c3a38607c28f9c211046e09ba8f8c06f005e0be28f6c4dd0871476e3538676a30b07dc22c803b230a109a06fc21903e2338c67391db1e02006c8f6802900ee19248c8825f04b6095c10a8f1f01be014c028844703de081c84f911308d611cc78680150c16042c47780b10bd61cf433d51ef80ee46a28f6cdc723b63c048f08ebf23ce3c328f5c53323d3020408151e78236006c8f2cd6700b9478e24c85a8a3c347740f851df927e1a9c12a8197054147761249190a3b707c410c91c38906470a8ecc4cb09b61b6a8ebc53302054756298855c81bf03c406f51d3913a474687f805ca39f111c82c51cd83a2073c2f5809900a2016400e84471e1a10a4305889323973ee422051c9846e46428e3c3bd016147162fa86daa38717fc21c809f03a9470624191af89ba46ba8dfc6fd0f1946f63d485a2a3771d1419f51b985f2) (q (ReplayFast.packedGroup 6 0x3e6e2989154985b14ec24b847e91e73e6c6d98dc508be111c03590d1044637246158c2d257a37342ff88f3232209fc0e852bd891624a44598fb9082a106c8658dcf227a18e400e886f002a14cc0448d8ea577125c89850d1844601ac22f8dc5088e43443448dcca1a3195449488b5116620a47dc84e12576432c95e8dcf0236423689e800100b93e6e22f844700d63e6c75e908d1e1e088c86852c18d4e126c34e50d1802e432c78a848f09464a9445a8e771052017408d812521a238aa846c223002e117c223908ca29b123c251508d80d6138495d9077219617fc78a92bd091e046c8a64f9b88be111c9608f9a88d310542344f9b80d6122c94288870432046c7cd8ec1211a4a9470d90d11cc53e6e6548ca709c21a2483b8f9b25794b0622f844700d64b0496152c58b62127a961c2232196122c95f888702363c9c95281251d02434471952c1a582117a95fc021257e44f2960c06b0446138495d90770bfe4af408d8886a2f724748bd52bf9146249295ec4d50afa225c2ec878b0ca645ca95dc22308fa150429f8211042a091c05852b9825644fc94852b78b7a127a945c5d925154ad600e806ea56721bc47a865ea5631a442d183c70f6948f6321923d08fd3c367868fec819b008400c84131042228445a8039087e128406685b9030a0174836882b24aa3f943768428a55f01ec0b281c2a30305048c052878a764a1a956c47d0ced4aae09b85410aed4aa623e8576a54f132426b91c4a54b4a8c8479290a547005c950c12b00b94a7e94784a0a37b125c8de4fef82663fba94ec07b02b206f2006c00d10554a6e24c816500dd4a660b281c0a52f100c0e252958b561972949c86f11654a462df84a088d344f431c8468a51f209445e528d8f52169a93dd27b08814a2e3bd857491e717fc118843911e619da451c8a3116d4a2688d8562a50f12642d25285802e24a4941d08f00bd4a062998872a4ff059449f51e382ca478a93ec07b127e095484f83fd04060a6a93dc61f1f8541ce2099072a4f301a410852778c861a7a92dc51d112d491604382f890e3466443852398292062a90fc7490cf5486e39e80b0a2fb032c052515d89ba029286cc20700a109061d482409d7f151475f50638a8a150c78050578b5621c27d9c875124111a645184689e3f139482b4f1da04a149a78dc4dd24ad3c663a183c10f693c361df81169e0317d42fd86da903f207c7dc913c9d7f194c23f4e798b9a15d2716c4850ced339e044813b2481339631c865c99c703dc92245938ede47148ae43cd8a763f220fcc49510dd052e037917d00e1037e914806280d707e42c980891e1a496c780814b01be39e4035811b0256490478c406b8112112c0a58fb31d7e006c20a802919c6339c02e906d246a209c415882d21fe12ec78e88af1fca21347e584290bd61bb42f6806b1e3212f40768057014a081c16581c7079a005420e841f08da11e423d86db0cf61cf408c406b8112150409d8793132a2acc0358fc89163272c3148a568b27496c780801b1e1a10540a580df1cf238b408e805d089641b42c984bb01da49da2c9c1f924b63c0400d80df1cf238b408e805d10563f9421485eb1e1a105483684bb0b263c644138fb121b2052c7d9921b1162487c4ca809912a601240e94ce1878e1a8a458c14b0052015c45880a5038e279400a48b18026487a2c9cf0d24b63c0406f8e791c5a047491c8f1c83f3496c780801b1e1a10540a5802901be39e46718ce7088e07e4095906d00ba12ec25f84bd105e209c415882d21fe03b48548fb9115e3f944268fcb1fe210a475f92350bda17ac78e92770112028c05282c124f249ec1e6807524fa3c7c91584e9019220f21e6c0df1cf204ac20a8ce319c23394673814920c605b40b4816b1e360be42da8531092207642af81910b2622c43958305079a13b47dd527d829600a46718ce700ea08dc130826305f2032427484f71e36124421e861f04dd49ee0a580290432192410a81d1021201340375279829600a493052778296209c7d880df1cf204ac2a6802919c6339c71681470a66436405180a90102021c16080ff029220f403a524784c2098c17c41f98296037c73c8f19248e07e2936c4d1238907e678c844724b63c0400d8f0d082a037c73c906d00ba12ec416884d24da121493b8541027602247f68577014605242d781f8a437086490d5277a4da496c7808447003601744138fb11e1a1054836814b1c5a436493a8ebf1e32006c02e84851c5a20b442684bb0296037c73c8ce319ce03b490f8013083a107c23c80a505961b6c3b785750b5e17642e68f211e360f6c0a68190a4eb03b47f8521ba43611ec939d20b21bd3fc601480791fe143660a5802901be39e423984991e36436493152718a7649be2e68576a4db496c7808447246a3c7241ec257107949a60b7817105f145f61e1917ca4b7052c014841b2346496a7d9c02900f23eca92dd25b24d2037c0a384dd029600a4076926b886e015c0e580a8a3ab16d48ea526988ba052a933c23700e1496e8ba814aa4a304ec8edc089022d43a6414911ca0c7037c73c814902da06342da8f1a9b8f249c3af41f9819606320a5c14b1e02371c22c8f0d23b6052c78081f91e3a037c73c8dc7002e04ac02e882b104644840f78fe5085217ac874925120c507e66e3801701be39e4095805d1056) (ReplayFast.packedGroup 6 0x4f7457080591bb600a457e824900d92bf60cf87aa80b32b842d780591e8a4f7400b84a7116a22cc41488af223a017c08d821915fa05240d2815902ca0a6c71f8f5304aa049429b848d1eae3d342ca85dd0f323d6257ec51d127e06ec7ab87fd07ee0fb42ea85db1eb21ee47838f531e9a1e3c3cc875715f92b867a29179002e2b8425388b5116e20a4411911d253a032c01c80211e754a7608d81c5253a0fdc71f81231e0d2b867a28ae122f3376c07993dd0f552b06949849e80b3016414891791e8a4f745608adf251f122c79d4adf9d1a128c45a8829223a04a49ea8f06958301e46ed486d90da214c0fd4059a2f23a345608f4527ba2b7c2e18f590d523d5c24784a3116a20a42218ddb01da01628bccac11e8a4f7403d8adf22f2376c570d28f27b62b847a953db82ca4abc24c828300e54a3e00b807b1e8a032c9ed8f532536007479d8039251e4caa9edc07b1e8a2b862db93db1eb23d342018ff895832b846ed93dd005201e45cc8ac0a4fb159c0534ae19e8a16bc5708d1b1a3a129c45a8829002e017c10c927d08863a3293ec5df0d5a2b9e88f927c8887005c2214ae180f6129c74688b5002e20a4221c05d2546046c094811d1e9a3c1c71f84d9058a110a560c6ad0fee2b0457386290c462b849f18ae2a277124c89d939aa7c7179c30853e1a51e00ea9eec1ef1e8a08149ee8ddaa7bf128c94790f8a7bb3cec7e1c451124a4a3c890481f8042114c40f8fc2a7b716c47a253d98eae0da29ebc08d02ae044a69fc12d1a7d4f5616281cea7a7086410853d1845208429e7c49722014f3609c8e46a79704fc1fd839ca79307fc0e753c7810e036c05253c59f9a01829e1c2352783192497b53bf8bfa17dc36d53bd8b624eee24684a4a773128c3d884a6a76f123c2468f54819b122c06652ad88de4ab29dac30105754ece3ad8639217921d615583ab10e949ee00c88b5116622dc44a8fb9104649ec21453b1891e12929d7c333042545a62a5833722d14eb61158214a7571154992934ea7530f4c13953a7825a16d4298912aa74b04a403153a38032115c21353a18036109a9cfc4d526cd4e76242847d0cc615f29cdc02108814e663a4865aa72f087c02f518d823646329cac01723cb04ac8f250bf80de070c0178031217d3ede7db92d2a72704ac8e8c55f23a2235a9c8d06f00b94e3e1f9820305494e369898060a71714ec945c48525154e2617f80d0898f02cc48840d78aa61ba426340cf81ae0b4406753878e521e729c0c3010e393ac69c08eb10b6e3a8a9c2c16d02314e0e29d9176a703170c2dd8f82a2a70a4c8a9529fa53e00e29bfc92b0a454df6010844d00714dee25484c2a6f30a0410853778bc63eea55dc11d25e12ade18c840895532aec55b8629155145a68b48116a6eb115c2505373a06a0aea9b8c28d08154dbe2408438a6db122c8a8536b8036017441488b526d311542515367890210c29b2c7870f0a180a9b1c145015140ce371871c971f159c37e87889717166c1e387b897131c1c18680ad10392e1e11890d0970b0ac415a903297072e0c5c78b8706862e2a5c1cb8317120d345c24b8386920d5c5c153619dfe0874764535f8b1249529aec9050d3d02ee48286a2816f02ec05b8014a6b7006c02f535988aa116c618535782864d563bf8578a6a708ac3015351905222d4251534f8bde4d3622a8428a6971a9486853498bd64d1e22a9232a68b1c543878526a467006c919534387860efc885534189ae441a99fc8170d814cf62c38910a677420446f5339916a24a299ad335266e37542258de0a66f11642298f34a66b1154227845b1ba54c9684984a2a6474c949915333809a074a998c817125d4cbe3118b58a65b006c83c8426a657122c25153298e261c4434c518580324612407c413101d4af622b92bca64f13642bc52458152028c1589244a64b4c945c0862b180d4c96316862716f94c8e5ba8bdb0c522f9a063c0c701820052990c4bb26394c7e31c848f10dd4c76253865d088e17ac21b48698f5221a298dc21f0cbd4c6609f83fb037d4c5e092853301fd4c5641492f2a6273f342ae53118a621234439457f905620a47f288b5084e128425d85af0af315e4237857ea61f0474986c21f00c14c2e23e810f042d4c2619c833d0f694c1e00d92a0a60b014c02a81e119c542f685e8062a6070fdc15053018a8e05742d252ff8c92085297ec5df07f6071244cc4271132157297dd08f09494be62249290a5ef0ccc10a52f5804210fa979c12525e3006c02e52ef81120ccc08b467da04a073a33ac67508e219f2473c68f0c31172606a85c91076239a41ac0af05fe034441988351ffe406427786b905714bb6056817f01a94bae39c873b08fd4ba6334842d0c054b9e1d8879ea5cb098c0b18072a5c7112425052e18836120423f52df8c9e462a3eec7370fba1e2296ec73321054b6e1da80b0a5b31ba42ac8760a5af06c41c18408a5ab1ca43cf52d38dd20c14968c35705714b3e3ed83c50d263ff281cc6e301a240e438e52cd8e7a02c41de9190a5971f0c834c3a707c12f8e34687b897bb0e941f04bd9815a03425bbc109067d2dc65ec8b7716e6186c5b84bd997ba18a43118bd897bb2f8c30f8bdc8b23123424f90690b214b261d292c78f9a0c1c38e92c3a07e0f8295ecfd322de3f942329155916e128a868c6430cf1))) (q (ReplayFast.packedGroup 6 0x112c89e544fa12610a2a26c5d105560f342d4890502822642a25c11d0246320aa23c541026e15eaa22c7490af950f63c38dd0a8031154214909322994fae242878727af192433c53a388aa4532992c8af0b294a3e41488b527c1487e9778333044a463623e82149d07086c741415b8266056ca1683b5037d445e3818602a19f4c94213506f824a4bcc8378feea0b30b140544ff181ca467a7f7c2af0556475a006c2af055a006c00692f09e6702249f54f318a763cbe2e885769e5316f42524f21a20e15f43a486609e2f4e848c692f09e17104c8364ec78276445a741c2ab055204a41e983649cf3122c228939a9c6b14ec73c4dd18a8204f42be432f826a0cba123c225065a091c1074d018c920cb4109420184023c8267fc02900ee4162100c201089e3c5a39dc60b11dd08069478ff11d0620a444a8e351e523cbc78592f104023cc4763420182361cec6e88d0119fe0802798c73b1ba2340467f801b25e210a49cb805f023617ac7988219090a4644324821503a219ec96683bd040e07fc2a093d705f13cbe39d8dd11c6a45d47944e359fe23a0c39d8dd11c6a4b149188f2e9c6b1cec6e88ff11d06039471a8f0b11663fbc8678f3300ee1eac7ee8f170d66483e3058af4a19f3fc4741873b1ba201dc39d8dd11a0233fca004fef8e7637447f780791e653fbe39d8dd11fde47047984e359052225497892f32742046c71a84bb219d3fbe7f88e831e2e18e420a943b263e3cbc29785331fde38d27f8cff11e5204ac2df921f116a22cc414920f1f724ff402e8f31043e000476392df1e6644f478b521f9fe24274794520f8256340467f882911a24ff498382191e16120c8dd85ff0976139c269856323b7471490f4ff1a41e3cc48ed8f0b0e7637440768ff12889483e907928f916a512a907d1db1e16006c39d8dd11a0233fc414889500ba017c9d084290236047410c84bb0bd638d48c88541011207447f680a3008a013c024928ea3b71cec8ba8dd0a14700a483346a18d42165239dd43d1e161164790943d1e160064a2588b5112a10a4a23943d1e160064a2588b5112a10a42f5882900be086402e811b2746483c741841301d21cec8ed85db0baa3ca479792f3262238d431b90a308de19ea8edc4bb023615e479492f3219e38d239dd43d1e16512c45a8895274612ec00c882900ba046c9078e8301d202a437f873b0bb6513239dcf290f1a4bcc39d873d23b638d2a26d43d1e16512c45a8895274612ec00c882900ba046c242857708fa150496693aca893024c00a52c5891a4b12716c6491c59483ea1e8f0b003201ac22b920f085248cc7f2811b0256047445b8f291c6a50cc2a08fed02da3cba907d44d287a3c2c0358457289217ac00c88b5116e20a4411805f00760864907544da87a3c2c035845728974cac78b5433891a50caa24c0211e2d511e2f78f30a2b710748ad54459d8e510e10f8922a883187c9cd543fa5d61e2aa1ecf17287e3b1c0358451287950fe5b18e131e6150f696f92bf1e65384e00b8d4b1c264e5aa1dc4150a62124443754398b361eda234c45308d150de2a38feea86b150409b9176a3bf14c42b051bb8906477a087c10f237550ce2dc84a083f314c40fc5431889e44f2a17c453227901e601480791731468623080b08f3f067455b46a1875a1ccc19391a10f3d1a6e35084770d3550b60448110a85713dc2d254298f72405c1dd8398a5bf092c96f488f8e52223c96554278e5e1d82717c6ef057119363268e2ea84b162426354238aaa4deaa10c30d2065404e056830520262f72a0fc877200150764448877111a218c15c86b7064d506e37582b8911f223c3af54198dca0ae29c0c6e52701505e3979082a82b0f143dc54138f86504639487a0a58f1b7c963540fa0de0182a06c5eb097610aaa05c7330f412e1e3538b86a8134cac8478060a80f0ee420453fb80c60dac441c88310594fbe3c38678a673256400a508b86361f94845530595da2bcc28d861b15ed4a3e1e19304a2f309cc7eb806082cf1eb40b385a8a1f71bd43924adf870e102a02ccf3b1e8a4a3c56f93fb280e3a34a048f5300b205b471f811d1eb30184448c829267101667a293fb251e2b7c9f78ddb280e3a34a048f53005245e402c8ed111223e847ac82370b860f6c25290fb04e1502694793ef1bb616e425288b51052018408d811d248638faa03d3ef1bb645e468d8d1d280b01dca00d22f01e2081c3d54adf9e8a3d349fd93ef1bb650047468adf0b6248c47a94adfa7de376c25288b510520394030811b024a04bc56f540387aa1d5c3ea54019e8a4fec9ffd3e1116a20a49fec12b00c14fee6b19178a7f30af410381cea7ef086c78353f5843604bc03053ef802e3d1479d89251f8622d441493ef00bd4fce6b1805ea7e31e1436d53ef80b23b4410d8f0704324fa29f6c2f9107a0cb410753eb86660442977c13925dd4fa60f793d4a7cf047471f53e588b6128a9f0c5bf09494f7623d86a2a3d30c948f453d987aa4f629edc1e104154a76010845127c224928bcc0590d5d446e32786a280b301647a2844f1e752b8688d855e95bf3c1c71f82c501120282221c47b002901667a293dd00b20a4403d80791d1a376c2218adf1052123c45a8f57094e1aa42e18f5880b33d149ee80591d1a2b8445a88290886376c57ec0ed0f552b869958f3a80b3) (q (ReplayFast.packedGroup 6 0x32be2d885bd1d69329611993ee993704ac8ea4c91890a19cc23e8574991711aca2e4c8389264bd263ec48b18f7008493d4c758d56126412a864322bd31bea27943298d3123462fc53710dd316e4158823104e3ee4248944122413156247848b1ed530a629985311ca1040629b814d0201305e2af856308c6108c2504c158c9209249d74c1385620acc1cd4883856a0acc08b48458b72170c7c8480d8892128a35fc44926551aee2ef81be85ab05648898475240d0036115800c85a705243ca8594859b23c442a42af8a824bba153c06311060d92013c08902720b14053400da3ba006c01385eb054e003465b806b0436017c4158fe505aa10a2006c2a7001a009c2f591dd0d7617ac65282af197a1154a3442a7801a009c8ee82a705a6305c2fe85f70d7e516c6a387870286441c2bd85dd05991afe60b82a720de31a4903854b24190b4e00680270bd6006c16984850f0e050c84a86bf28a9202e2ee92048d7f123c24691191b010b4e22a80270bd6006c2148fe5116e45349e0920b1ae641bc63a42cd8c92482c3598678801b009c8ee801b001a0b342f591dd05a61aee22a801b085222747f290ff116e017c8a6821b223233ea169c5eb194a31f40949346801b003401385eb05a632449e18c69023a48cc16ac44b1a510b4e2f5801b27860b4c22a801b00ba046c2f58787090a10a47f288b7094e16bc2bd853d0a7614fc609811d0946123464d400d804e477416a884519a221142f5801b001a0b4c64142d5804e4f0ca3994712692351c8378c6885a720ac7f2934c804f0b4c013848505a90b5e10a91c704210b5632493ad055b0754966867a804f477416982ad004e04dc2a081590226004c24286491f9219ec24d9226855f0abc155801b194a0b5462d812300ba209c7d880fd02060524297853719861264a2642d581f21504a4342ad85a605548ee801b055a0b3665b806b059a3242156c54d23ba0b5c15786bf05aa1aec15582ad0552195400d84131852305462f821b00be20bc4138829110a3ec440588b51d063154a25810306ca0dac23183d50eba128c8a8892d08ae203262fc2af0556006c62f944b00ba209c7d8810308c6454466d4c15a3ba30a400d813b1d8e391c0b48c150436017c4178829110a22d47418c9b091a128c2248c8a982b0a9c60a919103aa0b0441e4c29855e0aac00d8ca518fa04a402e88271f6230a462d810308c645446574c2998fa006c02e8829116a210c661886182da3b1a421c5b927750b4e0aa91dd19960b4c65b806b1a8e4fec837874918d2522c90342d39996055401391dd003634fc169906f1086317c10d93fb00be1d5c4148c7b116a1a94a308c749087056400d9207026650dc044847508de11f4889867b0e924fec6778c290b62115c430949085a705d416b82af0d7e0b4c35d82ab0552195400d8ce90436017c4178827110a3ec4a468c6f024603f4081836b06ca14dc1ea81530eba23c4421548d8036104c15682af19d2086c02f8827101600749038089291311e400a4d3f8036329465e948d025e50dca44805c999705548ee88451996334665b806b19224c1c4418e82999747740aa884520de009c0068ccb190620bc4428cd118be3a0c62a4cd182aa009c6418829116a4ef4209882d109a477466587490c9219ec2378cd1023634fc2a9845520d934fe22a84a699a302247238113193633bc0a485bf1a7d320e00d805f00ba4c1c1b18c829997329463e8757260e334441486a5116a332ca49c48f27c15246213948fa126129aa46cc5b20de32f2799c13f02b23ccaa45c46f08fa19eaa44c8291986325e45a93bc804f477495686750e92009c7168c97108a003465b93fb00d5325e64b906f290e4fec9038c5ea7f70aac154801b27f5521e9038c5a801b0aac154801b108a003463e8c8327f7086c09793fa992f0aac154801b19d232f410d805f105e22141b58123240e31ba422c01b19d232f464b82cd84363a0c441805e82ab0b140ea40278cea4f0c9d692cd03a90036983812b0b7e00344168457254a3f2c231855e801b41bc16b82cd05aa0b4c2099307025616fc4168829001a21347e588b50abe4be4298880d004e2114419815501a60632a42d2fb00b9520e24c816500e5520624c8074a8ff022408c526185f247c4017808724c147c684f91f0a583095424d864325822e6434f829f054201cc06183c7062e3e92933c01d24cd51f605f84b8a8f713242be54798e2a031417c5477827e42bc0dd5475861e501aa39cc5520de325aa38c12b023a31baa37c60b0f32302aa36c79915f551ae00d89290892513aa34c12f2465519e0959232a8cb10a484992c4a8c70b140eb5461a74631a2447c7c3111d50761a5941ca76708849d95429a09a50a2a11c6f12845404e0be9012a5f3122c97c5039861a40e25ecc2ff17b14b2636f92c8a57f116c95f52b7891e4ada0b3c5d702cd4e9600b93a49f9f08847e7533788b64cda8bdc07b22f54b5e18792d6a58309549604d01845a34023cfc3b90f3d50661809418a8270e9ca09540b875a502a9dac6e527694bde11492f6a6af17749ab52cd86f64b3296ec3ad25b94b9624d92e4a477150c91d4fe79fce10a29d6c6492759517e32885e8a8bb11dc33c545b890a351a609c2a718264efaa2cc44b0851515e2f59400a8ab1154a29d44f09454fbe24293eea8a3) (ReplayFast.packedGroup 6 0x5c4a5790cc909735646aa8ea30052181430f827304de0f241e983db046e01ac7c5912900e205bc0b8804d03da0be415e872300960c8a19fcfb91f06126c6ab8d53087a110425480231222231c425872704be4464894910b045205b419f50b388aa42caa68c4e90a514cee3d0933b0b8d52ee247952ca48703b4a7950b3a48642cca5d94d12a22535aa68d243216652ecaa08dbf091e54f2a67c48f19f552ee6de94d11db942cea2190b2a96f050c2bc5149803a43e2880c653042142ce92190b3296e006c25188b51052225402f84290432086c2f594bb299e055478950b3a202490c6b1801b2a16534402f8cfb105612344118f6f02ca45247ec90b321f1542ea9b8de6a60b0c3c17c5101a486440403f8421260952eea4b8dcca60b1abc22f8ae4a4874c14a9c924301e601dc014801b00a207bc0ff922d0d5e185ca8594bb199e32d430585ef11dd542e66692c12a3a32c2a5dc0f3005201dc078922d00a207fc0f792312976427c8898477003617bc9a788ef113a3f9487f88b7093e16bc0de950b0236018c1108ebd0c163b12a9cd443260b490c91694b701e601dc014801b19fe03c402886af03fe3f744b084a315ea4b0445a8829112a0174214811b0bd64c1430d85af15ee06f4387909ea48754e4921954129af006ca6c94d71dbd55066b18922aa7b006c9d554d980365362921ce6f1dba122c8a8811b023a04ac71292431ddd54e6a21801b220254e47ba914d116a20a444a805f0852086c2f594971e2554e688094b72a72550400d86af28d64cac2f588b51052017c10c8a55005207447ee953d17c1550688094b72a72006c357946b265617ac45a882900be086401481d1009a3f744b08af52a7b468c3058e60aa7351ac8a885eb02460474a4b8e7ea203006ca9e95391d32392488088b510524fca880c49b28663dbc0b6854722023ddca9fc5c3094d54f600d95391d32047402e8829116a4da4a9dd49b008154e600d9537a2320864a9ac05f2a6720a4a98c8b5265554be24a8c5e826b12640b28074822b4bdc199813508fa0452a96c6390d0954ae037800f01420c3c0dd514b8bbe452aa94c2c10151549e76c860b1de1468648291a0aa4b1c5438885a6aa47447c972849b05620c3c8f85521843a1d6c330551f916a4b12a8ec60b1529546e03b90aaaa33182c31855178b7a129a05dc25f01764462a8ac1410145544e0749059827e4162a88cd6325792cee24c8b3a9ffb1f7c7fe50d982b24512078c0f121b1543e91686aea4c300a403b8051040e07fc84f806d04b64982a86c3b7080d542e0de81c32a130dcc1c382148a571c3c295550780ee00a42ed80f3037a01440afc16302be52baa82c63920e5540e1ea8ea6aa030524763490992122062a7fc639092621baa7ec639092621ca7dfc4bf097a3efaa7dc03100294ace10e875b256553e60f7949ca9ef2b5c57d94f587761ee2a76c4cd29d953ce26c9362817708a405d910aa9e322d484e54efa8be1b6aa76c08b247553ae04393eca9d3126c12f88fd05a601d2a73c83d042153961ed87990fa922b625488ad26f5538e10e875b29c318e432f54df8bd6525aa6ec30923f2034aa6dc01d00e1536624593aaa9af123c9d554d589523eeaa69c2c103a5534624594cf8042533693d8924a9970634040917ca9934bdc23e92eea237126c388871304be446aa59d4af296504160408104a30f03ac8c354c783de18c27f3c60b1fcd531626c9248a3330e340e94fe78bde18e42148fe711de226c1339198a98714cc98f54c187720e1c20254bf811a0052a5ec2b103a552ee245848d1db552e615a82b1014952de247848b1ee952d63118af4a967014467182b10d961b6430181d281b7036c04380a2a96300a441854af840e07fc17c54ad84324f52a55c4e50db552a609c8116a94f02e417c4083843a020a8e5c8b30002472aa52c60b17c1528e00a80871079528606d80870191527e038847308ee126400a821700da043605f810ca93b08a49ea549b8452446281ad035270152662cf88028797081c1e55497845205529b1c2c526c5525622a844b1a59524648288fc91ef12640b688f70231041688681048abb14cc2ae548d88aa521aa45cc41089a34aaa43c44b1a5551fe2d685070b514ace31c92b28abb04842ae547384c605c47d05471845201aaa34c3db0b760642a30c0ed011204e4051545d8a664f84a2dd31f116551562a0857ca89f0ccc114820ea89b21e440c544b811204e405054418a8e51fa9fdc6030e06073a9e0d34302e504361df810d02e54eee22584591bc14e761ed82728f0b4d042bb8785220d4d062bd93410af14d360948190a4a3150492853498b824d1e1eb8190a58300a485c528385620752908c01d24213e9665b87231f49489e094812f1d3d4886a3f8146a41b3f3403152058a6604942af51c79bd616dc6f2506f858a04fc837509588be254a837c3f7073941ae237847d0cf1052e018814a9f23121433a939d0cf53ad6740812f1d593a0e031906b084d361629985311b313606247848b1bd135ce2d885bd1b091eae07287aa9a8f122c2468de49a7f01ec12a948325ca190c24d86a70d3e4b0415086d508061eda694c2330f0e19d267dc01b19d34a0c2514cdb8c924882668c48f09163a6a665c4570892369a65ec59b0b3e149a65bc02f02de13dc04380dd0191))))) (q (q (q (ReplayFast.packedGroup 6 0x452a63cc07b0492520c480853919f531de7038f8d250a3de2634c07b049243525d0c539212523be09781231c9d14e600d82190a7209242f784291126104c03d948322f6462c63c891d08ee18dc0fe8203048e083c03882b3005e47c463b8d6118d2360a29cc07b04920864210845f2906195400d917b231631e4123820f08ee19440f781fd04060acc8ff91f10d86180c2f788ef17421a045ef4079a3de01e48398538a127006ca8250738432432c03c822100d60fdc10c87bd00f619543568249054101e622a801b22e241cc9188079120233a2839d17125be533c00d92bd189a0ff4839934f1bfe11948495171a3de08643de807b0caa108422f917115c9424e8499486a55f1d54a7043fd80f6520c12885d502ca549494d8031093242bc8f883fd255d532e4678f9aa96f09248c550d5a2f60fdc86a54b380f65246124948298f301ec63c917aa90f16dc24f4c7987ee092414d4c7798ee31e417c547da04a074aa38c225219551a641786392529516e7e58560a0db12ec08d906ca8ab07f4122829aa89701f48b153f38282212a9d9c6390cb51a6e388869aa723516c8a653558bb652da999c223053d4c9e2f59182a51b04fc0e252618e1e1c4440351e18d9e180a060c237018145be3a48808a25318e48b7506f845e41ba886c15d0229442625d90ce9feb03947fa50cd825e4eca859d49d00d53c5e41488951e2d4266062947c9fcf04ac1614fd1823a0534a3442c38ea60b0a7dec2bd029a532a7ddc01b0aea15ec25d811b1d053e962a0813d0af53c7e162944a9d6304eca2a4d6784be52448854d57891e33a26a9c08924a2009c0b783371e3d2f0e04380a6974b078484c4b718246047473f473b828a4d52191c01b0bde5162003d0b3000e3b5c7738b711dd20c8c10c822100d60554a4e85eb03de006c225873a96e3358c191d0b3000e3b9c1918ed691530e847dd484b8bb64c9a060c22902860844238857a800f030410f8007216614e240cc0e909b25452319c44d224114e69dd89228a6b124462f40c1800e42cc00d8df11ec203047c4833f83ee207a060cf610036359c9f940078182001c91890b300360cfc4808cff088e14d42568d5d1fce34aa29acd2d1fce3582256c0f324c10cfe9168006818342cc7b0800724623e0c6ac8d5501e601dc014922d0d5e3e2430580f100a23f740ff8a95213e01b45b4883d04b600540608bf50b1e16246058bfd0bbe1ee2085c11d27220af2003d0b3000e042c749821f064717bc225880e82e30f6c0c9416f883e0052085c007021603b4859816f005242cc418801b272e20ac7f288271f6200a42f78429088e014c02b806903fe081c0b8811d221a04020b8d4870896446c8848e428217001c01490b3021605c20fac5d3251905c6418816e821703b400390b3021605be00d9397105e16ac10f85ef124633940b4c44b1ec5042e859810b03de126c00d939710563f9441790a90b56087c2f789231fa210ac139826f088e112ca43863709760f6c11b8f5f1eca05c42e987a90a5a3e94351410b843e00a44918447200903fe31f853510dd001e85981691f123d84225860b0d5e001c7ee8af5009a2f82003d0b302d21abc7b08f890c16112c751801b000e08dc07f93e315ea2f84034816e800f42cc0b486af1ec23e24305844b0052001c5ba8be100ae2e94133826b0c2e03dc5c88bc305da08a42024007a16605a43578f89000e16047b08ea300520c8c894806d08e611dc02581f5029a394c10b944f002a042c8ff806b011a024409484f916c2163c5a543239ec23e240a480ed03eb112c751805103ea48cc094812b00d653cc7be41f5889616047518d571aa6006c2f585f101fe08ec11c933303a20adc10c822900be01ac4178827105a04a41e990a9110a3ee44268273031606441b2836d245607d40578eb10b6a1cbc3ae88f11031001e8598f83093205a47c48ea31ec200a4225860b0d5e001c894806f046e05bc5f0826383d2185a0b7cf611f12182c225801b009a012c07f85eb27c648cc587817716d103fe8f0805f105e42a413881d107a651c2003c44b1f06355c6a9801b082605240b68e53023a01748369233104e17c42f68fb11f7248aca2884a9000e008c07f89110a723ef20b4d0b31ec205bc0b48491093619fc8598ea30052006c209844b27e6358c413882b265a3f9421485f10bda097c89490051ab235546ab8d5303fe081c884826282d3126c014825f225201c4025844702d10af608e926282d3006c8598ea327e620ac7f284290bda17c44138d63265a124433f8d571aa6104c0b48263857a394a0b4c16902d6098a15ecfb1023a498c62f8101095a1cd445442639ac64cb425d858102e602240518109228505be8598f6104c6112c00d90b327e620ac7f284291ac64cb425d882f102242a47c1849b02de03b4014805703de18cc1378717046e14b42948599225105be2f5849b1ab2355475180290c0a187c139826f07b608dc7c591290ba61ea40b781710d4652bc23e8b7100ae14348de4263a1663e0c6ac8d550036108422393f310563f949d084290be217b4a598d630bd64fcc413882f2152111c7c1849b1ec2212c19f8041196e126c6ac8d551d4600a4866912900de08dc1318261009a09c417c83c907b60af419187231f1552ce24d80290096038c88f806f02e252ca866cd591aaa) (q (ReplayFast.packedGroup 6 0x5c228849319d1229e00b8d56901b0abc743844d22e25632318d4c311650abe40682af088e13742198471296d0abe40688a724ea09943188bc1055e558c10c914d116a22cc4148fb9227a000402e8dff2a6e30545f342af9782106c8388481229a22d445988291f7244f400e800121720174094811d11e64af41578c1b2b392f0620a914d116a22ec4598829211253f44088fb90a5e2e8cab18221178217ac6178dc9186753e4a8c4bc1978230be095908c9783525c6e44ba38c7241c42719077090217ac672865b04421d2447988ff828a15f2318c80d114e49d447f8ded2b1e04ac305849324ea18e45d18219044201ac8598155049207bc2f58c79041e18c46ca8325232a23aa5d1d13b27f923fe93a90770bd63104622959b0bfe01ac6f88129044218e432e88f511fe3ee487f913d0002018a5b9d1dd1bb521b68ee8df8901b5644227927508be5644453867f04ca558c10c95a1101a30cc617860b12522f8457188b3052e0a641428fb916e62f045d1913d03b60c0c1d1802310d9203610c88a724ea45c48ee801b092620348a888b52a72568e44a9544ab23229c93a9590ab433f749f181d0ab2f496c92455938932565aac0c089028d229e95f88a6aaa31cf43c6554f823a38ea452d54f1149229eac995a1114e09241128c792aa25602453d071088e089445355a1ab4201aaac0c0172b01564e93a82232b4201acac988a6ab43005c0949581ab020172acfc08b014d5676241841b028a1e1c83884e320ee10bc9f4c4750af9229ea1788a7104a44869f49120ab370b140a2907109c641dc24080a90bf214743c25599803211340108039019653caacbc53b0b9a436c2c9c53b090a1364a768e350f02164aacac019089a017c41480ccaa3f4c44a8f5593a776114c6ea55919baa4eec8b8958fa3ba37c29d9c5a909f616b289dc639082a209c89d81f9093237ba89dc6390c16124c20a882f104e241c7dc94ff03f21a1489e85331bde08dc00e8d950e6305b403a42cd8a9a124c743860b08a650bc45088a52112241c40886891d4618e4234913b0d060ec439890770bd64ecc31786310cba1b7c3df81f304421d84166823cab1b477475152b188ee173427a92b0aab3556441555838d56560aac5c7871f2156268ee8daea477024491d456391a2158a648c5d90ef6121464892a70ce5561e2428fa4a73317ac9cc5585a5d61b6aac1c77b0ce956064138fb9285f0084a17557f80ea09f4037557d8c92480a1e6c499079951060b69440aaf708cc60a5579811252a2abbc53302420b0a234c021092611a2aa3c7552a8d55d68e29234aae7117467f5569805255a2ab8c41b217155be1248c78aadb047402e956b905222d4421556988ba419aa63c5eb298d559e2c38682aacb170c2525563889e123cab0cce90002557e99588a3227954662279518a52b17ac94a555d9f964e9aaadc45508963d82aaccfe50855523e095948eaaaf361c6c482f8aaab176c6015553828a490297cc787090a4be27c8c01b1052225402e8429084e046c7c85551823a04ac7275271890a49c297ccdd10a1e3e92723ce4725f1553e4838682a7e313649454fa58f0e3e923b9c77327e121162df8844aa9b17047bd554b844a0842807c6cd201d552697d805ea2d704fc1628394a0cb134404580a297cf4194095811d1b2d2dd65f38be10c462dd272dc48522d5212e09f8787109538c67188123025e396a718ce31024a3c925b8cb711c6204a470a554787ae0da2aa2c4290bd60552aa1c38d01493f4e3028fd2aa83080c0fe82f89d575504094812f1d55550673f812b1e4954e66d781291b9954de6d7812b1bf11cee26c873aaa5b0c948eb4f918bd612ec7c85515802a079c17c5173a2e60b5aa88c5eb19b53cbe29d81411e5d483600d812f241a3e6e3ab8f9aaa1711f42be5505851609fc10854d78eae158aa67d3272465523e08e8e5aa7db02249d7c13301414d3e75581251c294cce1bd80a6a60b523c21452bd823a04ac6cd82af1bf1336e2428cdaa46b1e1c242867aa0cb41946d551fba9da1b6a8f7c64901524b3410a51a98f0e3e428b8d2750d85093e17c824f0546094e1dd869e849f093c12950d582723fb2849c2b1039d3f4e3278fd484a7094c17c4e47a11e4c1a719c249266537fe094812b1b912f0e15893049247092c88546c3807a1b0c4918da9003617bc214889d21fe48d49838129023a424a491cfd3113a209436192351246046c10c822100d62f0c08e93d5058a07bc0fe8203007e032c78f80a118da31aca754bc39fa6224c7dc803d25be3a948fd8e92913708bc0aa46c38d8600f400d85ef11364b7c91a811d023617bc00d940118de37fc7238d9c91374b7ca008db08d87248c10c82210492226c32a801b25be462c328820f056617bc91a940118de046c08e86c31e5a391c71946c38842525c162949d0bd63fac30181fd040648cc36193ed02362f0a44dc03d00364b7c8c5863708e211f42f78fd3246a500444d8fe5023616ac45b865b094e1d242ab85af0af63ab2849c06b1b2a0abc6f650739f72209a63cd2ef08fa4eba63bd0810f412e8696f8e9a807b00f42238cff007a14e622a93ba80f311642258dea807b01ec8d492df174214e403c807b0036092463481ef03fa080c63b8c791aba35846f98f63213e3f4c010806d113a00bc412803d0196) (ReplayFast.packedGroup 6 0x4472564cc7124ea3064632845109422e1445a811b21d12abe93a8ac924ea0acc1578acd091a2aba564c5b9091a0ac461c8c65254a04ac88e8457104e20b46828fb1109a13747de4ac58aca2b245628ad3258a22d493a8ad515b247746244ad991a249d49d3921f18552b562b28ac9158a2b4c24692a495a7111c568845108ae0ac415a8d0509ba47f40538d37023604e488e8cdd2aba20b2568d275056630e41578acd92463132565c44f18712b261599250958b15945629275188e16e42468017094222d4414805d0252487c6754ac5a4ea116c6234565996215942288449184a2ab646b8caa8acb32c42b28cc518fe0ac415a8aad184a2b1465f92c50ae603b445a84bb0142234408d91d4958b13642b94aad98fe0acc5568cbf24a2317408e8886955b1594662848d254a31fa2b2cc7f0aca32fc5568c2519622ad62458aaf88a24a9247bc54711ed2ab62b28cbf185e31fa2b2c5cd0ac923e609e88f891af00a4ab8457381da52e22b2cc7f05ce0b7446b8565080a10342b985bf0b722ab465f46658dd6509a2b9c2e705ba10343de8405068231fc15982b115a62b342b98af10e5e1bac55783870cca19543af892d124e218c43b82b9059e0c9a557cab50256047465f88f918b919961598aed042a193c35745738efe0e2c65f812b1569159663f88d705660ac42b28ca70ae62abc65f85bf02562b4c5668ab507420bec5648af107262b145658665283a242a332c6d50d960acc3de87890cca0852565cc7f155e32fc2df88d702562ad42b28ca70ae62b24578839325052b261588acd05f60acc56986cb05ba2b2c564890a95971bac8434ab190c60ae2557cc7f11ae15942b98ca705660ac42a68aaf15a62b34558872f0dd62b2c82f890a95971b2c16e8ac98f7a1f3482d8aee95632bc43bf87870d6a2bb2557cca70b8616e46698aad998a1dfc29d90e68ae7329c15982b115a22b2c56a85c30b7e16e46698cbf0efe2b6c39786eb0ec224b4493891b21024e04a058ad915ba1f8456b456598fe235c15982b102522ab45578ad115962b544a8834b069a170c2df85b900c22b6c6698cbf198a20bc3bd85730aca16ac66394e125763332557cc7f11ae2abc2df8cbf0b72331429d83d719a60acc158813b27e231746638fcf044220bc2d58c6715920d5c5584c67998e31747e7882f0b5608841598349156353848a18ccc955f0acc1588ad306862b32556c2b305622abc55683431561235e46b8cbf18fe01fc617c0292ae232ac7238cb091f3150444148d798fe30bc66285b911ae0b9c17588f9090a3e9462e8173023a05340a28b16985f235c29d807f11f245d42428787195632c42ba857b0826112483648d798fe235c2df8cbf0b72331429d85c319a64fc463f88d70b7e32fc47cc07f22ea001c65548d7994e0b9c16e840511f228f446b48f985660ad447c8a2900fe2e8e014801491f30ac41a18a1311af4b0403f42cd804a0b3446b848f0c7249d46338c2f1746378c09590c527c2371445a88b3279a20a46c988f900b92e8e247927504ca41c429d8447094602145d14c2f98ce123c60e8c2f08b6128c45388b5044220a4787911d279a332e08e8e4498cf49d4633848f183a226c79b88611c6e047488e8829116a4cdc25148d7859a009446b48ed89ba009a46bc63924ea099446b8c39187a379442188b51052422466590b31bc604ac4769310a16741dc27085f9220e2e8a665d27511ae319e3178dd291af123c60e801711ae30bc7b388432ada22d47228829223a04a490f8f0e985f123c31c907109c641dc24084470bd6128c45388b5044220a4844911d0cb604743a48eb11c56319c632959a91af226c00b8f39108655b445a8e371052447402f8129043255bc77f400980124c7a44dc45722e10b3632a802524ea37846968d2b002e235c24c82cd185e3d7495190cd105a01ac7e593cd1c8614cc7f38f6507f20b141178d2b1a5a53b444d85f92336437419a8396985f106c27190770902566c27085f91c6a53b4665943e91af009493a8de1002e34ac69686391ebe493446b806b2b363d74951812b104e20b48598fcb1c8630bc8ea48d78c7204a411088d700ba3d74417929520ed493693a82cc91af08840948639274e233c46b81f921fe0014031513b8bd612ec21b50b39f6254bc846c00b24c50cde04483372951332e29d85cf0aea1ddcac24c2f8976009a610c221255d307694792a291d7120426a88eb1c6923e600294c291db001402e48eba7324d9a46cc7730ae9203640d88bf09891b0e7c085b51f0d18be22a9170895f11648b842cd9e6a4eec3618f34804b203416682af24ea18bc1669275055e307c6118025101a566c6d5822f1b5210541248155293a513c2f581ef1b165464a6188ea804b20341579275059a09946d18da9089e182c0128dab095e18be5b18dae895f124c11090cd0eb60004a709075088100966d4844f0c16307460f8c211846124c20a90770d1213842f585f91b5e441c31c8ba311ea23e47dc88d9263e23b489e922b29761a0c257858d2a3218bc0128023076213bc185924c901b0abc93a82cd1b523694ac48ccb22e10b3640692bf059930564119120859b0abc166806b2b1a32546498469182a566c74f42cd855e108413282cd16c63a8a166c017219a0b3474f4c158a6214cc75093cd1c21203695f880c9783))) (q (ReplayFast.packedGroup 6 0x33de22c927a819b391c0664b7196e201aa63ecd1b105222d422d92c496e33c4c5b88cf918fa33da6e6c54702da4f3a63ecc7d1e0e11748ba84dd01da37340a38e7f8146003c9354dcd98fa3c1c044841b174533e65b88f13110e373463e95731e0d33de4438dcc96e331f47838cf919ee39fc6e68b7122ea3c947184b718236106c7888b711d561e4e3c99251230e0efc8ce4e7f9e263c8c73f8017006631f47838f251c6212048388ad911e53c9607484dd233d3c8e08d8c7d1e0e05d47888b711d56434c838854124b531f65698dcd08ae3c8c73f8f131c8e03347928c7d10521a14978886116e13c8e003807b1e4652443424f2395a6373422b8f231e4a4b1463d8f129e47001c67c8cf723013c460448b709e0b16243424c7d80d611442488e7f0b723c147838c7d26e93c16240806b006641c44798ec383ee3f0a73ed11f25ca47c26e5c401242521a620a94fe892f125c4344cf5a71a20bc41484bb0b5622d498e4cf1a86e38a2342cec31e0a372c34291751e451a166788cf51b961a147968f2b088e42d473e806b202a20a445a93e109163c4285ac029245e01dc85a4f2b80d63cac7919015105222d49958f10a02b372c3428f2d19ea33c4a028e7d1ac64ff2795cdcb1d8645d47824ec38d0a3cb46e5920b15a533ce22a806a8d0b372c34292751d8533be00d84492a691a16788806b091e372c6778cf30c1624a422788b5117622cc4148895120e3ee489e843d0002008ca9a939704323cac7fd82370d0a18fc31e91c11e0a51ac87b85f12029481641494f0a3ab2ad4aca51d38116466a8e1c829116a116c9dc51bd9136001a8d5c829116a4e8a892c49b2249372e0358dcb23563cb495f8f108537100c14d51aba3564b7c76151ab80d6372c00b8ad91e2146662458451253d415e31c905719c945961ed8200a2bf18e498d5145864a4eb2892d0ab0c9e097c008847f00e6043c8854c7b8916113463d50f788924e82875c229042943a6110821b1df506ee072813f0375439e8cc81d08db31a4c1e287b48c3318640f486d905f142ce60690b318231f1c60850b38f7e2f32608c7cd1821421e1e19478a0db09ec18b950ca0bf006caac8062a017006c8e9842a9fcf01bc03981e7215e54ac8f84fbd8a8204ec2bb43378a960cda66eccdd1ba13e963bd90ea9c8b13e42934d87a20e4a2a6bec4970d461a743d486b49af301ec0124d75a44245926b5c01b082614cc6b54d6f89c63cba6b5c86f104e323269bd58b116934ce0ae91449a5f05b42d44d21843e4ff4417882d0b563f2c8d584671fcd346e092911c9a2f005c0314ceb8052520266ec14501124ccc9284ccd857204c44208866998f1fe482d4cc582fa2f7215dc2ff0575191632285e8997f00842458457299930b620d848118591cce39983269957074418894af005a52fa646c12500b905c62e08170990f0fe46854c7f856631d6111820e98e70504074910298e30acc15a815902660442633c2b1056a03949d74c6585620ad48294c478a8e0acc15a8c4698bb125c8af4c498c8612146164ac58bd6049491942eb98262b1468d82eb18922b4e93a800685d72b1468d83f9000e0bac247848d1b0e49fc6be42eb958a346c00383f900f6317408d92f1105222d49ba82eb02ca065c6be85b11ff235ba175cac51a36001c1fc82e905ce0b74175893f15a6555a62ec3f922f60acc15883f7045e0e52562c3f901d22b12623c15d02312b4e95f8d3687f30fe41328c13000e311c68d841b2172304c62383f904ca001c68d88d71892007469b845115a5311e1fc82651826001c62388d71a0a224462383f904ca304c00388d7258211e4643821f00c24c3c08d888318c1311e1fc821f04ca304c00382b1056a311c45a882900c243f408d8c3109ba029a623c3f904ca087c609800718ba129c99584a3277216bc2468c47191a30e4699909d21ee34bc3a4853b09aa15d262ec92908b630e2623c3f904ca304c003935926563412617c2b3228530ae0228014983f126c7d0912500e5304e15993ac966f08b4584c2b325fd2c061e989e295df09940034add87a6264a56cc1f7253905ee0bd817f02ee2cda0bdcb0902f62c0256ac4670ac12b4600b845b19d12b2645993b09247051449145658bfe07521fcc56507f249d460f8ac9190e115c8b88ad0959349d460f82b1056a005cab8801d191a114426e8ac929712b468ee8c9e87f315941fc8ad508b62b4256acad1083642e400e8ad385620ad400b84dd014a2b2605380cb0236470a562c4dd29712abe22b900a92471e1c60943f9955e159493a82b307f249444918c311a2e318429d811d223a209c4148fb9116a341493a8c31055e122c0108451087e348425084e90b5e170c8de8d2492470acc1fc925124ea153456291dd12452b1644d900b22e1248e69b8c4918e6112408e90e901990fe693a83f91862344c9518829116a49d49ac909c87f30fe493a8923188e391c61c49238566115c5628e47254a123c4918d3c958b115c1598d6b1ade5104638811d223a20a445a8ac918ea54fc6bc43f9a4ea0b341fc8d131136311a1fcd275056616fc5628c311a2e34849519441025620b46308fcb0a66481416187490eb6349466b86a907f21ea42e98804958b49d49ac9170955f15945628aae959335d41578d2e955f2abc2dc848d15922b44566c11d2ad6) (q (ReplayFast.packedGroup 6 0x1ffc14192e9231611dc47990db12021d1458b8d7118964a946ac4b17859a2c6a3a2cc990e8a32820c7c40504464b7c55b81d1052a09ecaa0919123161c3c388863708e210e40c787ff1ce61e420c7c149156e0f2406585af0fea17642e98549031e2c5c64c418f8a92063c4248b2b1afe35c4a1d8d3896571524166906316371d146bb41e796360c4c1da80e9080a088c122910103ce4b6a58dc313076a03a4202900f25b602647f6822308fa43d258bcca1190a1d16110875b165515262a48ced025232622a4c12b025e32120f3c2f505960ac47f684790e8a15240f394490db607340f5945e83cf11e423e944903ce084258acb15162e2d242c78b50962f162c2c48b4c962b2c5c58a85871635386e018824d00d936ce31c90c49953087c9fb4ca7833a0434a7d41e383c6005242ac87910a931f675e8ebb247a3af475d8ca90d0a329c6d98c7b1cc603a426e919f00d631f470d4ebd994e48a2654cca7249a01ac6538db318f6398ca1b8e1b1ade3b0409291c2994f31ec73187ab03fe081c63d8e631d8a32a46538029213e444c0368473294531ee75e90d31d7631ec7708ec521453b868698ebb1d7a31ec03584471d7a122c8698ebb1dc23b04653801b27562dc487b95930d09434e7708ec1090245d44798ee120e23b02770c06b21a63b8475d50d38256434c6d9911d21d3116c90250d3aad23b160358ec51d76466476090d300ee398c770d307105222d4874845525213b1686991991d8201dc731806b0b7e3af42458ec5089e1282762d0d300d63af4245841523323b0403b8e63025600a420d8ca9194e22d4459882927fa0864762848323fa46ec2ff84470976139c26991db1dc13b1610c8b7122323b1400a94c30112386a869c06b1b66434c8e1c8871d79434e03f91991d82046c0928e1b011203a4869924ca33346648e1924da4523aea8ccd19900d548f68e18ec0a45331ec75e52138ef64fca8ccd1991d7947be7f891eea333470c03b9198a38745d4838848111e54666731848b1d7611248cc8e1b233b04748a8519990c2398c03f868521ef45d475d9433116a20a455d8ce71c3543a62458ebca1c348149834c7b80d636cc4928db318f601aa85ac64904564eb433b86790bfa17dc8b9873d22b61b6c2a4847ea167006491490fca10f4a8c09590e0a0c701ac8319087216642d493a8dc2a16b4afc96f8f08a16701ac8319170a10f45c477f5063889e115477f4f2f83d60052796c73f0f653bf6242853b0ef64e2c2bd84bb02363c2a77dd18b0446440423886512336495c36d870503a93bde22491709de71774775c77b0af13b862df928925213b56a3480609ce711c49544e278ada0e2c3c74dc18c92084a66ac74505ad334e299846891f7516c47d4b7d99a62df430d8b7e99a718a43118c049033106c831924e8b273b842c98ef31c4e3bac6e0936d1da9164e6e08ed510323bdc6698cd5000e12642c94e5b89b23cba713c8191dee04ac7398125286e389a6e0ce5b1de63bf473984211dd637042418efb1e5a113c7704f2d90323bdca1b8e2708e204949dc88b5105220fc02e8fcf00060804a9690ea9e3b470c68d4dc19dd6206477b94371c4e04948d78dc1110e3b8277ece5b1dfa3bec24191af1cb63c747794efd9de63bf478ecdc1254620a445a8eeb0b7e445277ec45d0caa206477b8cd319aa53b48d784dd21363bac35a919b08d611c42fc90b30f5e1a7c34c81e90c29396e40c8ef709c614ec2408e5b028a49ba72dc6891df6206477b8d6f1ce641dc2f58201025243a4030882f0b56339477e8c2d8c9e30b240cc8191dc133de1bd867a95934c7c5644bef829a04748178aba97834094296481990323baa399c8770e652c3e63984d90282176c06d906509f23c7240cc8191b82008400b8b0f1ce616e45668ab52332389c77980cb29892c3e40c8dc108a212445878ed5094603a426e919f1c4e114445a88b310523ee488e8d1b25ea046c0918ef309d202a410085db0a4e0b2415f905a961f20646e0802108a212440038b0f19ee1282587c8191b82334c66a85af0b623bcc639885b27e6136442586ff259a396c796910717823bf412f8fa29033334c66a8b0f0b5e16e42d88e731de655cc3d5807718e620647fa8ed50596071c04581cb2a46001c8e290de961f00a4587951b161e00a424885811ce62fbc76a8e470892006c00392e318de42447798643116a17ac10c8ce7210e3e425f7c0ed21692c3e07680290b022c3c7398bef1daa42d626e917508ba426c2f0900521f614b25f7ce4700363bccab68ce71c4d2c3e77e80ed02ea33fc3d586b31fba182c5fe8b0f0a06146c2878bf518122fbc2769038a1673bf477093e321652bc63c78af0a167113ca52449d893a30b2843d2351e59405626b8e349e5b080410c90e90ede3cae32482d68ecf078484347638ec61adc3b347bb85620c4417c43e7878a1eea1f1c3e7059e0f8a789c7e10db12eae1af834f17552eb61a2835b06a62eb2606cf13181a30445e74f23826a01fa6b7c4811add372e2ef8dca9e271e548594665869a1992662c30519890abe0ba82ae9e23088ca2a4535882a14d2786c197298132be2df8cae9e0f08bc9c74cc78636331a378c0891e190aee37882ba8e670eb4399402b805652823d5c0770f55324e1fc8c929aab0bac6aa4cf9890a48f2217c41b085d) (ReplayFast.packedGroup 6 0x413433c4cb188b64532653c48f1e51313605180a5058a051a58fc5eb163d3096226939a981312ec84d4b7f82b224fa5a4caad114d2c9e59385311a9d2ab61248c7e914f32e44538c2519620ba416e820b250a086484948a799720bac32a8aac841f229c10c8b09041e30bc357420f914e0864159820e914f2d2445391dd1aa92cd600b90b6959712642e881652259229e6268c0908362d2493a8b351596229c5bf90b90bd60074672907528612b2e22d8aca914f229c61c4c098caa30bc3568b4924ea2cd4604935922e2229c6184c09969249d46048d0a9933116c4534c4d9a562d2493a8c41166a18e4a1788a1211234ec5bf420fa12609fc1074c09966a2d243558c41225235525bfd4bd05164a0a59acc2f16fe2cd46264b7f985e357487e8829116a249469e4b35985e357417586551692099459a4b57802e0cfa5aac11b1da92d4e9d68006969b0ac415a8fc6969330bc60986ae967f259c59ec7c712c52cd693a8aac966718845474b2d95a6235c6854aad95a62ab2593c2b3056a14bc299938518d52c9600b8ce8810b0214252459f8b3e0f1c06287b70da613e2590c3af015a21aa40cc5fb10312c7e00d90790855110e38182b1002a110ca448b1d8e8e456a24bc49727dd2c6e1db828108192c561db828308190ea61d4832695e7332c74a490f87761eda328c3bb0fca1032325c7fd0d69179ea47934e89732b4c03f442d87720edc6034329800e3b42021c04300e90c4e1419214853f553c7444045858a0112133cea9023a3962111c46d08f619ea0a5c45719f5043e394858b07664cea032c3ab0651011e2c583b328210116189814b008a0bb41114045829601941898af316fe19441dc8b4901320114812850d0bce1fec3f7852101da2c5402381cd166a2ca2023c20b194e2d540878b22808b02640498b490296011425c846d002a19445a480930132052c022864b07722dfc133890f008e2cf2133c09d00ca2d240498099053e052c02284b90c962dfc0e682670a3a15e42168c9884cf2c745998b2d164e099c63e464b888e2d3480e864a808b3fa4022804f03962aa44ce8627134a00524cec99d00292aa64ca8014897302645a4814b09722d3459e8aa90d0f012c59f4047808e2cfc343490f921e2c6c5ab490f921e2c7c30d8b20921f188c3148b5289730a7c04e814b121e024c32882f115e60194592901d181212e4023845f23761aba25cc703013a0ac400a816f08f211ec28584b89813024c32883b916fe2bcc0a58c09002a33b623993dc9813011c24d8073167f06cc03f4b258e0607340a5829f01322d2404e84330c9640a48fb934b167d243e04c8b4919324c8c14f8af3029614743ff8b3e853f2d2404c814b1812326414f8fe9008a013c592890e853f2dfc5a480991812019414f8ca79f46185264cc1cb203a0a7a604c14b0fe62cfa603c02900d92f6e2418438966b2d7c1a78b34967f03a4205464b967e192a5a6cb4d0c5648925a6cb570c5a2c7a498c93128152cf65a68b3c969319441dc8065023650b45ed490f921e2d225edcbdb029606dc20587f516fe019404e811b0c9a125c10b4c0588d64fa25edc11b0ca20ee45bf8065013a03a4a16864d1ce6085a5e1cd97024637225c0c46b08de16a242ec85d0d0919460a5865096ff052c18983b704452df60ce8b75877205ca5aec2450886085a5acc129024638325a2ccd9025e34525a0c46d08f215da2f3c7f92049131e0128da6892f11c4a8543ffa18601aa1f7c58f098d093e38787110ffd079e0f38d5b16e1079e3ab87551e99052e032809d06260ac4127870f204a148428f809907de100c1ff87f90fde15e40499541092e079c326811708ea052a0f3cb4113462c8c0f3862516b1125e12786f90e1e0ac481283ff07de550414681d1168a179c24b81e716b7106c3014b458502550401881ec96672d14599834f164d093e032824f05020a3410746698cd22dd4310862d16fd125e04c809300ca407424b81e708f2045a24bc281051a06ccad0901d0c860bb40f58ab7092e05cc7d0429f96ba4cbc591424f80ca093c14f828f041d2c562d38b150d092cfe59f86210c5a2c8259fcb1d0c462cfa25cc4b90e8e1b6a5a8c41b1687199c3014af38e220eec5e1429f849e2df414f8b51039a2bca592c0930d9f05bc30a46878d0e185a127c24f16fa0a0c36794b515851b3e1db871303d22f0a127c24f05062bda334cb75181218945c0424f80ca093c107464b96862c943128b5a885b19a42168486849f2df45a88313056207341478a8f0d9e1c4c0f386150c2e192c24d824e96fb072c149829515e62d46032932704f60a1c107490f921e2cac5f047458e8a2a725a6cb1d0c522d0a5a4cbdb180a18846034b2b8c4e302258dcb5b0c3e2c9258bc47b042d1d1631489d68d9f2df47ce8c068ca30c4c111c0e90809079e0f59448831f00c4a4f410f8c3e18ac5f0406586260ed407484050446019480782452201019618983b501d21014165809903ce2adc04e82b1031e072c328810f0ffa0924719918b00ca11eca24465186260ed40748405059602640f382b11786456c1228ca7231619448fd410f876a03a4189840523ba02741da80e90626101404c81e7021e1d1415882cb031e1b3c55b47459ce652da367c09d0e2a1c3c2918447044603b438886cf05964b7c13285490f22)))) (q (q (ReplayFast.packedGroup 6 0xa641dd87e920f64dc40d0868b0d664606349910aa2f311fc33786b0a2d70a643f486b4a20b507c42f468b8e86405c48287b5220a151c009868b0cde1ad289ac30f0702101a0f4c71303d20be2896c69903d21a7a894c4830bfe19da889c483086544062e094d696fb02e45be50f784362dc2762c1c90421367e1e9812922f114ae38a852a9b2f4b7c9058006810b16f404291b29b1b092caa54c578c9e442caa591a0872b0e546ca4c1b83c23b125cdc2350ce91a5631c90b6892f1e1c24b462f846a55d22bfd07709a2466a29fc53f25d615f21cac11b072a0ab45f381290afe363a24bd3ef0d2a125a2bfcb9b1b2218bc22a8d930f0e006c245857f00be086460ccf912a6118be6cd862f000d2e6e60d8c1920ee138c2408b4189a2466c2fc87730a7e15f21cacb411b2e04bc6c78395045a0e545a08d97025e363c60d8c191f8e36445cd906f08aa315a5cdcfc71b22006c70685eb0efa367c2de845526092e4e0b281be89cf1df46cc439582362d046cb812f1b1e366c88090f71b1a367c2de83950d6a08a41628b9b17262b1c0da81b9015245ac39e8b8e872b366c60d8c1907ee00f4117906f1b2245ac1ca873d09ce1e226c6c229058a0fec60d8c1922d64f2c39e91131b1a362c6c894972336134cacf5113858a4f2c1fd916b0e7a306c60c803d1b220e54269919b02a9440660d8c190432087c6c6803d292e1dbc6c8919b09a60e5287bcb411b2e04bc6c787531b3e1d246ccc2c504524f2a5a0c11b1682363460d8c1923012d0607485db27e613648bf8b4121ee366c3bd8d9f1b32006c3448d90a1ef306c60c8d8b1b2241dc240906525d6466a87ac4d1292e396e3b793be9b3312144258e5b1b1e366410d848d0b6e5522869cbff18021f345e350d189aa4d5258fd2fb272d229625d8b1e8f0b182c452942e89934d043c284c90ee5430e324822d27dd428e45a82191f21424e35390d0999b155466650798f96154c33250758f0e125a810d54301453fee24084e319b93f261da83b722153c86187831703a53c7623d83b5076e085a77ec21919d1385e3c186789c2b117c52a437986f20852708c783046a088a707c22b0445383611a81549c1708343a34e098ed21dd48ad47838ee21e0c8ad455b8a621d4c2ad4cab84ae3fea650c21104fa527264fc0bd09f105461d5908302a2211e423887e990b0e8c963406d80f643640ac800f00d91796373872b0bca1b02560c5b10a622b0262cc44f2abd30ae8b986788d931f943da45cf8e5e01921cac2c5014e05549ea808b010e466caa083e906620e5225bc4b7043e086c5b885cf292d00ae063802a8b9f087c25b821b16e23a8c61585cf1d1a12dc61586d70d9210843014c2b843e12dc10d8b710ede327c65082652336001c7464ba3a93a021ca57476f8ca60cd487545cf883613440458e99125222dc4118d4b1b5e527426980271856313225bc21b0432173c2ff84b70ede2e8c03544d1811613425d1cb090bfa32549d6833522b61924108920b1d4a3a4c5ab8da900524fe4a51476f803617ac22a84291fca22dc9b4920b19a112de58486491d0e39d464493ad0bfa17dc97b8335055a4efc8ad84b70116192497b82ad0ede3a2c1e68e89093211fc78e8ba31b491dbe3b78e8909a3051416284d1014d1dbe29b81250b624ef445a882911a2465c3b744b79912150c88384b709663a2c74493bd211e1dbe6468017293a0b140528c2b1b49173e10c821b0b9e525c584864904ca321410893ad077a1dbc11181d103aa0c440f082f90786031c01593da8edf192410893ad077a321458491730ede11b40e881d50622078417c83c3011202dc063802f01911dbe0ea86490cee4eb439e917304220ef46428b091f8a1bfc352915b1d0232ac6d18b571ced1a5623e923724d9173e2428649161219ec91a86770ede1e04642915b042245cc2a08fc90d2a1dec13286b28acb173c77e42ad8aca41d470482ad043e3852156c56504320ab47068c5908aa384262cc565043241d4704821b1c160ab47068c59116a482c70b93a31c21316600d95a298af4eb419a9191292e4f5416285eb277e0784919808b1fd2046c05042ad8c92120c9d685ff055915962b28e10893f44d424f4565a0ea382462c8c570aca38546c58e0d1c1e24a445a88292112018408d90210902138427190770bd617e47904d8b88aa510a2b2ce0f20ea3824942892919de362c45a8e0d105246ec03084e30ac9153e2a7915ea0eb41d493a8d8aa0eb383c70892bf25be385a2f3c44b22e115962b288b50bce383435f8e0e8bcf40848e085e68acb40842f3864d112a0b1411a90290aca3832814c01b08aa5512810c64d043e4084a6f88b511764224854865d0c6e527411481ef23e540864948e0ea03f1d6c8e84fc78bfe525a087c55302fe1f040874fa38aae0d846654fa1860e05e45ee48c58dc60fbc462871c97b30c1c371817d17b2407c15c4ee18fa23b827cec31b20b5010e021807e9dc30c1c0c392c320650f0e1e191b89d8b0f0ca534ec18dd64b4275ec4a90989398e15d901f27111af635b86bd098539661c88fc49c6702bc06a4d7f870651d249cc58f07660fbca0888cb1271356e3ef8385080d34f6056817f2711034e05780d29a7702bc25484f12042034a67dc37f2435332e37482b910ce205c461892f09861af43b04cb99e5a) (q (ReplayFast.packedGroup 6 0xabc73c8f5b0c0a3f5260bc06110563f9400d8079085245c460b5009802211cc13c829100e1305e2f58061105222d44168fcb08f611b480485bf1c8e305c8f38f76a01333dc1fc90b123aa314c80450b188f6107c2398d451eee48247b6500988f6107c2398e05241237f267cc41b1e923d942258cf70432106c7a4801b04023a9c09480631056208c7f28cf90816164c1e9882f215242c467b8ea70432106c7a4801b0252018c41588231fca33e42c983d3084e12ec003882d109a11e4236801108e601d40a4934d148616bc3368575148e154c7c04cf988363d2400d8d651ad23d9467b847b08f211b40088473002649d40128df500f23e340108427085245c401c8b9904aa12ec2f58f8b01960a44052867319f249dc37f900886ff0dfc10a509586f2073a83fc61f14a5406e80d8345069227c280dc9e3069e291a717ce2f13c60d2c5054e2f868a0d0c4ef417f82fe05f451e4d7388f6085267bd07f203633dc03d8d971c5d33de80d807b20fe406c67b935b105222d403b8d9700f245346778f7899ef41fc003859304322d9423d821519ee087c175876f083a4efc2f5821120fe006c80d847908e601dc6cb806900f21acc9f790ef1af635cc9824cf788f611b467b81d4a0ff406c20d8f491e7e41fc2c980771d86377a83fc41b1e92406c03e8ddf1e7e4afc96f8f5aa037106c83f8f4922da425480d85930022458a70bc47b08da08cc70b507fa036164c008944b20fd45b620d916d234301e479f84511bbd45b600891cea2af106c811d3352129406e20d901b20463d246928f3f1a4e113ca029094a04741fc8118960a0ff106c03c9094a047099435a820f203600448889023208e08ac4a450479ad2099420e8b652077396c708502388aa254c02790231a8a5012811c01b0026122c86791510976046c051501b84ca1acc4b04e2f8d66107c3088f652a3a3e3269ed4431eed34be7ad860b12b9332e20f841b083a34946938772998b314c7088e0498af1bec3014c1b932628841a88a4697d712648b64819890620625f2c0af061a411c38e4bdf85c641fa5ebc24b18ad2f56009811306fa04625e9c575013e15ea15ad0fb0cf9024615a8091277d2f162469486977b15149df4bb38c4a2e5a5d3cddf110e3cfa5bcc70f0a452d96100821b0b251ade35b87a083d707ac30a431d863a306a5a3c7370de61f643c54b0b8b0e42047ff941105b24cf2574c571237d296e1dc8197080924be18b82952109236e3df872925b123061c287f3061e0a0ca864835a03647ea3cfc3b7050206cc8ab476584524fe23b1c73d0f211c8637a86028d7b28143e68a028ccb1b7c963871d05b240ea2f2c547093234ba05cc0b9078e166c0b9901724a21782262c4a901a6230426245958dbe1f2c38e44f1876e09ec20641e983d23e743fc8be8877f0bfc3758361204507ce3f78f9c83d31be45d986f717a61bcc5f586c50e3e1c840f48b0b03e62f142ca8341069a0d845de8b47076a2ddc2048b6502ea498c73141f38df22ecc0f48b0b05fe1bdc5e9871f05521bd45ef86f317d607cc1ab92d310be219c40b8fff118613c42828bd70aa61f3c66541e98dee2f4c0f48b650de62fac28f8bd70aa614345ea86dd24c64d7a0f4c71f0e421be45d986f717a61b740f483bf178a0ee40ce879f081a0d0415c82fd15d10efe37b8bd303d21bcc5f586f917661bd45ef82fb06ae38ba0f4c0b90a1a2f5425486f317d6147c5eb85530e421bd45ef86f917661b74365870f10be219c40b8877118624bca1184c1168e0efc2f28ba703d2306c5f2861f16f10efe38f86f917661bcc5f583b9077e2f145de925b0cc9179638f86f517be1be45d986f317d617945e2835724b617bc3b145e58f3e0d041b992288b2b497c5d386f917660aa437a8bdf17d61ba458582ff0572217c43388171ffe2054461892f106a13c42828bd70aa6035c35e85ef0ec913c658586e90976296c5ea85250e1a12a4057891109e24dec2d785e5092214c446d8594906b1be45d982ff05521b1c8d08d3d17ca2f5c2828bd50e1a2c840ec861483e740945d982ff0552498c1d2817d24d62f4c37b851109fe1c945eb8bd516f21c342c4883517d60d5c3e78cc5202622340f9881c906b20d41a0835506862d1c5de85712aa149ae8128e631765498e05680b3161614345ea525fa04a2ecc38783b706363e7436586c70dee1bd45e9925f16f209ec0f0840d05f242bc0ba80ab1cc62c2a92fcbdf0c3e2fa44738be4a4b70c8428f901117ae1f3c5f5524f8ada1fc4820524da702246480c93b4a47b02bc731523782120efc67d5229a0062ef2912c1a922ad486e18b8287080924b63af8ab1125947ee1d183dea3870c3c1c084049f4302cc2c487d11f420c1c446891b1192470a574cb7905262ba28fbd0fb0ce9331e37a8cc6a3e7117402b51dba6a201828e1c4ef0d721c7281ac6e50f8a40d415c51b9a82e04c4420887e8d170a643f491990d154416882907aa3671bdc7ce51818e1a0b6c46584f282a303ec0a85179a4be01d283dc2ff28351d0607d907a8b430a643f485a10d161ac43498c1e8b4316843458371230116861dd82990fd23f043458387226a1ed42d080130141168639f874105321fa4a7a85a122f11ac611686b0a3431c2c0ef8b209f8306cc7e05199846a1ad28cbc91b270141ee05681508d17) (ReplayFast.packedGroup 6 0x199c335841f170e184456c80790cfa0c4c7488c509cbf397c4f74e9199ee396c3118e5e98a331444ed4e5f95460d6c5224d259a4a251a72dc41b1dfe182c784427f9af63814333866b083e2e1c308827f2429386622f851d00a109fe03c827f050619f460b4e059af6107c5c3861115b201e423d8e0515163864111917304220854984827f05062a6c4ea8a410f921f1c3158a7f152e146c5294e19851e0a2c3368a4113aa305c54c862b0f9e294c28d8a7e9c0f09fc90a4e0588f611b470282270cf538166bd807908f619b4108828504fe0a0c9678e0513a628fc54986230c4a1f245478a510a3629f2702c41b0022187430d861f13962764700c45f1bfb14840284dd18c36295a6bdc265169211b45c38d4515b211cc85a4d45883e184420d8d072a3a348a6a1ca9d152a34f631189d6970f2e1c35390251a5e0c7c11881ce9a5f11ec236901120b61bd433946cb85ba1b2c82d4b8788e61a9c7e98ad904ca2d24239847b0d4e4ca4236841f152a418430a8745225a2a345c3847b08da107c2398d5f0e6e40f256cc07908f6106c2398ad91a5e348c35393289a5f106c68387110e1e1c4c3058a9715361f1c52083f70049305e60b8a989a4f27bc31089ea99ef27bc4f58623138d33164e58ca394ae32863118a5295b308cc23d846d15b2083c3c1867b083a396a629c7c3148931464e487cd13b1305e54b87cd14812fbe22f8ba7a66a2c0651b8a570f9a296256cc2651692385a47fcaa1153a1f1c52148d9953e2a743e68a42894f129c54144e592ca06bc54344a7953e1f2c54e432388f6089c10a40ef95421f0c54f4079883601e42538cf71d220c8c100812901dd0c8e20d8079094e1394077cba71e9101e6253807900362c042c98bef064603bc35a432399ee23fc5b283232a6a3a9a077c4a7041e006c46c88ff01de107460b8223198a1e0c56c8d68982f006c2f58429113a20944868c531cb52c065808bef97de129c03c8a5496032fbc253807911b223fc20f8b010d4e1844529860b1f1a32fc7034b019f1632fc70248d9894e2c0446c807922e1236647f84a701de106c6ef845311b22fbc4f248d991fe2c04077847b083e088410093d51b1a328446c4bef8836129c22f4b018b26129c20d8b011bbe37448794b01894e01e4a21859291ff129c20d8f3f00f223fc7bb8d3d22e2164a47fccf71d3a35146a180ef08f611b420e88ff06461e0c72d867a91ff129c20d8f3f00f2006c67b8e9d1a8a350c23d846d083e11cc47f8d5f1eda4a849028f64894f33dc2538e9d24ea0c8c6a28d43083a2c0481d8f76960333dc253927501de164c20d8f3f0caa087c25c894891ff106c79f801b01de11ec236867b212617ac7bc94011ec923668308d2e894f2364253927506472d9419144a791b2080467b84a7024638640978ce71d5d129e67b84a708364db474848d999ee004c47f88d92aa63aba46cc4a719ee23fc20d8e911946122c1fc88d9055a04948a848ff8026554c25388ff1c8e122c67b83f91af623648ce8e5e91ff129c2458cf707f2106c0098d2709ca03b446c8e412aa63d442df8533189a12ec227849e894f03bc67b841b1d4e3d246b48d65003649d42c984a712924d6c25c882b1fca0c8c3c182230bd65162191c59301de33dc191820091b3004c0768139066e07c48ad44a79aca087c8238f8a8647102c580418d8022004c99c40ef982e03bc0c684bb08f2004cabc813906ee029a077c0ef094e0864804935b105222d435f8e56831b402410c935b10563f949d08c171d7201e2077c0ef2012305c75c900904324d6c4158fe5097601e49d040efa012006c10c935b1056208c2538013182e4084065937d08f211b420f841d01de0c8c6298dfd18a20632191c013182e03b4810418d8ee623fa077c0ed201208649ad882d109a0c8c253801b1056208c065937d031a16bc2398479023a16d446c90db104e3ec423d801101ba03bc5f78075029245648d24bef98a220f20c6c11d019611e40088473031a2fbc0a4807511b243bc0768c5101ba03bc41e48d981da3802253d009182e004c25388d909764084076807891b30c8c46c8f6d0256402410c935b105a3f2c60b8c9b1ee642c47268533271a16fc7b250b182da2f5246cc4d911b13ae693a822d000d236660b841f083a350c6a2877308f211b447f44a79eca402410c935b265a12ec1918829116a305c2538d451a8611e4236841f083a16bc2df88d91ed92f5623c8bd4864733dc74e821920124d6c4158fe521620c8c75c50b1845a305a804cc1709ca08640308dd188363cfc41488b512523d22692c62312c5332e23c847328fd05fe0bf89b9031226c2272c41b1a4e33dc7488d2508da04ac08e90091ea239048ad8ccb09ca3742804c41b19ee3a4423d846d08e6046c08e91691c8134be20d8d2e9fab418434e4f5ba0c2272273cc4551e7d33e622791da982f33dc67c82190836305c74e8cef1d21305e67c8cf7040208640948c170b26102c1e989931cf2001c10083d30252018441488b5105e42a467b83f9002211cc677884304e23dcc11b807502da564c0a34e7999ee33e41008129182e102c2c983d312a201fc10c8061105222d4416884d105e42a420d801108e63cfc99593a904e2111c0f7823700ae01d40659238982f086403088271f7211ec20d847324ea402460b8f3f1bbe))) (q (ReplayFast.packedGroup 6 0x83c3b98b46a50709fc4c9927b0026159c28f80a2a4f701e423c846d0af6269c2be87cd0a22269293bca9d15421efc54f526f8f8a2a72935c0790026028405381b70a32129a931c47b1f89094e23d8473076e094a92fc13902761024a0383b524410a0e1478282a4b711ec1085209815a398a8a9c59b202d3aee00980a10a26029a13fc27f1d7641b6147847b05070a0c1084ced883e33b275dc2230d6a09fa1c0cd2512b909fe4b0841f07023aec1468d450c2a088c9048a9508f6496c836827f22a5496e81e8d3d151a494637a8f9ca4130a3435a4ebb84463aec14c86b49d7711ec9bc83810446106c4f68ca91da2088475d438188f654241c051fb93b629643158a9096372a3432c8a9e8703088c009838116360a6414982c70e8a40947ce86f7014d1d163a28a8c858f107c20d8603058e073a58dc38123f611ec904922924722c6c1085239883e0b8418b86151a8548a611186b4a413409418d901107370e6c1da840ca40b01e423d8211042a2c6c3498375063647521c0c223051a004c1c48381240a40c454f80a100f2147c7e08a9d07761efc550520580260e24146838100f2028405385191f820eec8ea51fb802606b40d991fb070202828fdc47b0026473c05051e78502462a811d111204547568ea91e715121efc54351e78f8a1f2c55351d595462a943e08a84a39f0dbc10a47419372266c514874112f5467600980a4a2db107c473516981f638a28b1d163154e1f2454351638f9e1f0c54451598f9e1f4455148e991d22a8c3e88a86a2a311ec23682350cf143be8038214a16b2a943e18aa2a16301e447487cd0f862e2c552509380f2291c52287bf0f9629245c58a3ca08f411c75d83db1ce9411e1ea83d71cc93f862038fc586ea0e2410a4f5b93ae0c5c5214eb98f9628f2474c7cd0f9e2a1240bc9830f9a25ca262c747277e384213fc3b5042d088e111881711d21314336866704fe1a3a460ca5320c2272a347c41f152e41840e8427f902e1314333866d041e088c13f847b08da107c239868f0c52230438887371abe1e0c7e281d499db1a3430848c18cce19b4107807918a61f1c38d8eb9118233b435948c19182075275cc41f0e2618543c18d4585c23f82629c41f153641844ee471b883e3d6c520468f8cce083c03c841f15161c4c30886150d1a1e0c17082ed1526101c3e38a3e898b23a440b822304fe01e420f841b18a607bc26286110c2a1a3434787191c0a117c38d862915221efc549471b85da0b8403c801115462a943e187c1148a2a1420681b922211c66315862d151d1a3e23d841f0446205c4748c53098a1844347866b0421131603c841b152e2a6438d87190c5a1f2c5298a7f0a3a117c287850312fe00cc53284c514e5314e4748817044609fc03c8c53152e305c54c89d50f7e1f2c18b8a9b14fe42140dc895c98a7107c62986109a5f107c545906113a5314e20f90610d1a27644ed87bf13b923a620f88e920c2409ca3e48e9902e23a4336866720a20742474d025044601e40098a9918a62a6c3e088e898a7088c54c881708f611b46298a41198e19ec345895c98a7409403c80130f9e23a653f851f0a22029240bc0791a8a088c13f841f152a418430a82e905c20bb46978745102e290c20684070f06129c0dc89608447088c4748eb918a6088c6a288e91d7234f432a841b151a424c2f99046a12711ec236904f839219e26a2c47b08e64ca46a2504788da11cc3c190b49a7b34f454e4eb99a5e0c6c52148e9844601e475c902511d2073c81e8a8d13ae19c43128a9f14aa1f3c28d8a82a07b187c4eb4eb98446205c629c61b1539205e40b8a9c91d30c7c69748178792195403c841b083a1c5c3e388d9151a2a843888737277e17ce1758d0a844701e41078c531d7217cc11181d520a21bfc4749009102e186c3e38a9320771c4439b915a902f314c75c85f30446414440b5009948a3f4e30d8a3e91d3314c2f98eb904460754302827f070a408435945f39d72314c302827f00f219b411a85f30c362a443e686b3204228fa2f9ceb918a617cc40bcb331c0e258a2f9d0091d72071c11a866d18a601e420d85f3152228543e7835714fa3bfc035851b089e29422f9ceb90e4a1b7480481c70cda314c32a80790022004c30e85e30be623a440b8fd31c0e146c4b287cf26713f4e7e98a0d1d830bec76050098c0a3ae411a827f0d6640840e38c53148a28fc30e85e320114086836904f19d9402613f865508f611cc39286dd0dee17cc47488172012422c83686a2a013282c51b8a39057614844b94fd39522187452c4dd18c36258a599cdd1166629426e8c61d1ba13d46525861d14c53ae6629841b1d7219b47a8861f0c4618945488a8f14a2409428a8a1514c60bf4375845f0a1214840198a71098a25f27a8c9d30c3651f44ec4eb983a2314e13f8c530d653a4602580a49af7188c3128a5698a746446bd866b039e19f4333827f00f21a4c629830f2a1a0dbc9d64c5398a2188c5518c53154935ee6bd90fb0cce181403c847b08e63a443518eb912ce25943df89629d7301e420d8e071c0a4cd4310820715462a943e187c1148a2a140dc84f09d231a4c8c84d279a4e2792703c41b009a117a702ca5714b21efc52e4d7b84fe1aca5c3c41b1a0e182c6914ad98d7a27d2189c41b1da6182c764427f9af6381c13f8d7b1c0a) (q (ReplayFast.packedGroup 6 0x83c02c838f0ee6418c35a4773883e106c20e877326ca1c4c549861b15350e3e0cf84e486f301e4145827f0782079c1bd838f06f212ae08d8eba871f079c08d822300261e3c1c7927c86f7079c08d827f044601e4009837b07821e24255828a8f1301e413f837b0782079c08d82230026291452487bf148e12ae39e84ab0f110f065a388d286f709fc03c841f083a401c1bd83c111d2291475c8a468783079c08d8223002612ac37e80a686f71d0c0f3811b0446004c1c6890507820dec3c4cb8f014d0f060f3811b071a241423d874307821ed46c6827f044601e435a88d88e43288408d847908da106c07d80651c7621fc2be8841026205dc2b5c51312e50e3623c8013022e454c089428ba16a1f343e38aa6833f088c25581e704fe01e40cf83790f1d067e15886ff2076004c08d8479022e11ec1c68a4914421f1451e856701460a2c51e841b033e2d640da8950833f106c71480fb023a26c40cf8e74871b0ac437f903b0026046c23c811708361f1c5a38a350ace0d1c05183791c5215ac1c689c48ddf029c26c84e48d7b1c4439b820f22b513960f3811b0026029c37e827f044601e43c48ebb0e6e2d1c2728a3c8ad70d1c8b4438f80f2079c13f8a4503f6159c11184ab0236004c1c780a289571bfc39e837b0f150e3e0fd811b08f2106c009811714620d1c1bc8e2901f627041c6c19f023a39d21bcc47b05170e3c10a41fb8236004c5a38a850e221cdc84a820f22b61bf437f80a683cf0e341bc84ab04fe088c03c847b083e106c0f386030d8a1bec46c828b14362a8c85a82fb1d8233b436c8865182e1af442981fb1d8a31420fdc1df083609ac0fd8d7b0066117a145c223083601e41bc827f03ce107c30186fb11b212ac3e69159206225920f3c38d06f212ac0f387dd04fe01e420f81d320c20a2c3e692290fa2107c830856d17de15aa145c38d03aa074c1bc84ab03ce1f7403c847b08da106c377856d0ae20e4c5a38a850e6e425436c828b208e4aac66f46ef871a074c1bc81d504fe088c03c90c111b10e361bc84ab03ce1f7413f822300f240dc46c86ef18a20e343e690b519da305c2e6861f151d173620f841b222d0e3603c837904fe088c3ee81e7095640dc37788e911b2106c82a838d0b9a2592377c223083601e41bc827f0fba079c255903711b201640e581c722b21f34547865913dd17360d78291208d0de6111837928fa15a620f841b0e410de6255807908f6107c20e81ef06f2263c0778569038e1be4877456980f20de425581ef131e43ec0f3854d0fba26544cb87cf0ad10de61bc84ab03ce01e423c846d0836464c8128725132a1bdc14585750bb6411a1bcc3790fba088c20f841b0e42439a1bcc379132a08bc11186b521f612ac03c87dd0b9a0de44ca89970f9e079c2a6856994322a0c54686ef1d8215a4282886714ce29d446184a909810de63ee847b06f140de03c856d07221bfc81b8b46a4f72a0c84ac7d115392fbe30d8a7e968f2d1c54487c715092d1e3e887c91549263e82889d68ea32a843e48a828b9b1c3c0f3841f083a1b2c3b9459186860ae22b5ca7d0fa22a3a272c7c5149112ae13f84ab147e088c20d8591148e425402c865913c615ac52284e5038e18a44e444e5947e107c0e9906109c915ae2c881e708f211b42b581e70fba004c2b490250a3e02922c8c4ab03ce1f7413f856d147a290c13f8a3f0b222914828947c8b2309fc03c87c5149233b4272c61b148112ae0f38223083e106c2728c5704fe088c03c841f083612ac39088d8895709fc1118079148e106c02c87510eaa153423c846d083e180c7f587030dea28e42ba8a0b148a16bc3df94191492219c67688c30b9a2904260868500d6188425584a90b21139611184e5045e1ad484a44e58fba09fc23d837f06f2291c03c847b039e43ec52288d90f7e29245a38ec486ff11ec1bf41e78fba139423d827f03ce263c52341e783ce01e4111874904fe236452287bf149233b4520862318a22fbc35a41e78836088c20f872100f2088c20d909503ce409487381d521830a2c35a4379871a0de284ac27f1485265615a81d489cb1f7420d8079044613940f3822913292d6e21d8a94932b106c03c822303ce11ec84a841b00f2088c0f3847b132a43ec1bc81d4932b01e43e6874904fe11ec46c8b5b2169139623d84e50fba263e111878f06ff0e4c1bf44e5931e1f7413f822300f2106c46c805922b249ec27289950432106c82390e70bd64304330527b9546107c0e4906124532a4430d8c16a2b301e455187c7154e09fc46c847b16b52fbe20d820517dd41561118bd9883e106c9fd81d096b708445a3c47b0db21d0c10a499d802211cc03780710d262e2a272d15909c926561488964931f263c4ca89978446107c20d8721204a074c54f828b2451265615a902503a9263e3ee822308f61e3c37987890e7a0e4c10a4989883e2d6a3eec27f044601e44c98b470fba26944c487cf0f92269c4d486f30e6e1e224c4c7dd134a266c28f80130a22028a3eecb4704fe264c11180790022004c3e687d10f8e269c4cd89a913461e3c3ee8fa70e6e41541a086fd0dfe26244ce8997131e2f644b4851d0c4e26525a3c27f132601e4008847324f62d1c4d287d10f8e266c4d489a3259e3e9c03a4b4784fe264c93d822300f2107c20e870f2506266c3e489a31352) (ReplayFast.packedGroup 6 0x143c702851300ae14e2077ca1d033203bc54c80351546188c4ed41998086291c03c80350f2a49dc10791d508f611e420e8317052a066435a840d08160bc41da84c4833305d40d281b7138648244c240ef806a010c52380790f2a49dc8ea841f0c2a259417682e1053206e420640358f2a01e40778199051600d428882b1064d00d603c819905161444533819f1432141428d851f14ea29544c0838f05fe43ec81389d7152a00d421d8d3a85172a7c3e08a828333004c0cc85210a2a40940524199856a0a2c0cc8a5885170ad410780ef0f2a01e43e0828b14fa1444193851f0a224672145c72900f21f04384819f0dce0aec290851b0a2a25ec284902514c229bc1458a12857701e43e080ef05760dec1d491b314c10ea6288841f0c562734830861d14c90dee527851114950aee39480790f821c240cf84230576293a193c70f08f611e4009851f0df2456c3a383b525ae028a15dc19f08461b9c28f90250a0a25d45068a4d051712a413cc2a90bda4cfc15d40ef8f2a010c0cf807906f614445218a39056a146c51f8423146d010e0cf80790792010c3ca87c306f60a2c077851b0a220ad452c81fb94d6108c5484043808607ec5518079079209e458083270c5a31421d1c8d903ba076c60b916d15b10c9e55180791602107c830827f8c42305a13cc04303f62a8c03c83c911b22a9c6768c170c463144703896483f7010c0fd82b5153d07ee021819f00f22a4413c827f03f509e60218a91033e09e4543827f8a362964211851114d509e60218aa719da2a643859025143a0aa417d819914b209e439285090a421b1453c89851e2602bc0c48a0527120e8c0ef8fb484f32a4430f89da83332a440cf8447084629ac37b872523f5010e03c87cf04fe010c13c819922c607ec36c86c50e4a0ea20ccc27904fe010c0cf85110d3a0c9c28d916d0d6214141e286930db22e2c3dc86c50e4e1d0c2c0851f0e4a1bbc0cc83a50e962734532897714be1c84512474b8846274c545897d14e228ac390c30303ba02bc21d82ab23011bbe4e58a4b14a225d45268a2314a60c0c0ee86e9015e1c3425482ab07424dda193c69d033e0e3c193469d80f2107c20e90fb0dea409c28f82b501de299c4eb8981152a141480386e906061c2c0ee8a75145e02bc15583a1069221ac42f82b90957409450c427984fe010c03c819f04f212ac28886ef0d3a03bc28d82b50d611a760cf847b08e62e2c28d8721204e0ad434e47218e4229544e58a510d1a41fa390c38f0d1a1c8421189d30c4a2a2a390cf5114c91bbe0cf90fb0a361ac427286c50e491ac652e8a93084629b2255c0790f9e067c20f916313f6167c1d18a6f0e1a12ac87d90250e4a418453e8a130dee29fc15482fb14c2077c2118a4f0a4225ec0578fb6895701e40fd916307530ea453e82b5847e0ad21d4c9d119da187c53f43278a36295213cc01108e601d211fc66b0ad108f620d9334835727f421189f8833326ec21189b48173107c460404380f21f341e4801108e6269446c828b0172010c51887430db201d20a9c47b27a5010e05c807907921f3439783490332205c02182fb0132286a021c079047e23a4155832507920a2c25589c1074a236402194150b2e29dc05981ab13de09e4193887b103a054c1ed86b118f506ae23d82190429010e11f88e9035627041d283c911b2107c2398ad912c6010c4f78269075221f442c823d03b2077c3098c16847f23a40d589c1074a0a2c1e488d908e619fc3468693182e2b640ef8963008627bc13483a910aa08fa021c291008506661a4872f05560f2403c87cd11d20a2c25580b913820e9446c830502fa02b40cc881d0d97054c3468693182e077c56c415383b201e420f8613182e077c56c94150b02054c4238326895701e446c841f0e161c3460b8a770d1a184c2cb82ed0f71066603c87cd017227041a483a510f6400205cc079051623a41e488d9078e42c42cd8be30d26305c56c83c70b3601e43e69153146242c43498b9f0b3e2f8c5fb8a77033202e403c87cd03be0d241558983060a02bc365427f8236004c25586ef204a09fa377c4ab06ba01e43e683c9083e107446c88e9051633b460b870b09be144c27d9007130629dc5188305030602bc15583a101a220cc43b886b0b9e077c4e08ad90d2642c2365c81d10f6400a272c3c7287112ae08d80790792004c05380a3204a23a420d80ed0a3a2e9a1c7ca8d0846299a1bdd1631492291c3e08a3c83cf1d44521419f833e40940cf81e702360de600980a704ff146405042238d9640ea0fdca9f0f9e2a0a0cfc1e704fe088c03c841b071e067c0fd88d9154601641bc85cd151e19644f7903112c50de625588e883f70e3c0f3837b033e28c41bc8013023611e408b8079083607ec7d389c101f6318481d86ff0955067e0cf838f00f21f341bc81e7023609fc11188d911d233b460b861b1522173475d438f86f2004c0f3811b08f20dec08b827f044601e420f841b148a0e3c46c8a4718360164676874b0ea61f2c60b8a3d0e4226c41e3859b0f6e1b143019008871f09fc522819f83ce046c009819f0ddd0de613f807906f2291452487bf148e0e3c272827f06f20e3c522807914921efc52383c103ce046c009927c871f01e413f8379148a29243df819f148d0de603c81e706f6088c20d828b06f21f1c51a8aa1068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5720c6c31b210a24bc14c89530532106c0088e0082c3014422f415181de0c6c0a88035204a287a098c0ef0636111c0988151056a083c38780ef00ca00d40cf847b08f21ac450f86f705062c720a8c0ef00ca2c5423d83bb210a552c204413181de019401a8f9d056e111c15a819f0dee1ac449781d281df00d40218a4901de290c15a8ced147e290430e804301de290c0a88131002628dc0aec515014903be0218a4500f2019401a8a490262282c37588d906021f2c51e815d202e28841a6816101de2c020b0c5030bc228ec2a6850f14720ae49bd88c310cd05760218079148a1f2c51e813114160c0437582a9006a29242c085970b3628ec4d880b302ba28841a6816116020674488818c833b010c52283011026231a0c6c50f147105860218a4505520c040ae8a2101661c1c03c8161119a21d41d186210e350586059819f089613ca0aec0b300862914383807911b200d4524841f083a1d0c8038f190db21a3456c8c17075e077c16d88cb0c36244451f8701147104c6812804300f200d452488d9148a33b460b90090396188c62840ef99da09fa032c065204a010c03280ef148605440ba813082a30ad451f819f0a3228e42118521146d04c65058a43056a28fc0cf8973026228e42118a370a1248f451d4131856a28fc37b85150e4a28dc31589c881df019407781b10a22004c0db80a281df019401a8479083a11cc07782ef05ce0eec1dc83b505160fac5448a35138a16a437c84f9143e29ec1a68f0481df03bc032831b080e04c40a880ef2331054603280ef08f608540ce8994826303bc032831b080e11ec098821506e611ec8e7926a826303bc032831b080e0e1c89a926a81df03bc01a906d15420fb4032831b0022004c09886c90f7205445ae900e82a311e42398161285504c623d90cb04ea085c077c079006a41b455083f7033e11e420d80110026241480b8f19049634cc0ae90cb242a044c14682870352014470a80ef0eae1d546fc844d1ed103be5b8806b0ea6112422b8de280cb01e4098806505fa03bc3e5803502a2063217ec2990372129a0d2c1a5131a0d444f041a586c60d3c4c84065826201e407787cb006a010c20f841b11b2292451e80652126139434686a70d8a305c3018fd280cb010c07780790f9628f4032803500860bf4524413180f203bc3e58035008606945248a3d02620bf62ea9016826301e407787cb0086069451e813103462542098c043034a01e407787cb147a01960ba8065035e2542032c0431362288439780790f9628f44c98c1b00ca03ec43d887f108204c42ac8a390ad60eac15580350086292403c88d9015a1b2c5c441a580f203bc3e58175006a11e4008801303ba046c0a891d5094e4ce41dd868b03423f044f389b9022625ec1b1819914520aac39783ab0b9e1d0443d8581171253d45f1869314fe077c4fd415180f21f2c0ee811b02ea11e400981a5037206dc0898961128a259c4a081510332253a0a8c0ad07762584155872f06a20eac032815110f616045c494f517c61a4c4ae81df129507760ee81b10372250a0eec0110026266c0d6933883330664482419d876a0c3c1b7840681df00d4021847b148a2a941dd80ef061e067489a91cf080d06760218a4500f20aec17e84a681df010c52280ef03ba0aec021926b148903be50d8043148a03bc1b0831881df010c5228a1b05fa03bc0ce907b13050c664d281dd835a258a0cec079094e2a140218a45006a2a941dd8175063206740d48407138226942ab819914620eac07d91b8833311ec0cc40ef80f2010c5228035154a0bf425383bb08f6217c43b80ef13060c640ce81a9080e27044d285cf146206663a183710db20842077c035154a03bc05680af1382167c53b40ef8086291450d817512c606b41df89a4806b010c03c8795006a475493b80ef0f7e29140cc81dd05fb06e44b141dd80f21efc15d81dd076a004c205840d06e6443a0eec0790f7e286c394870908f611e40098a31075a0aec2058d73070e269408b81dd13b20c5c58a821683bb2f7c1a686eb05fa077450181db075210341dc89c1076f0194558887a87530aa416f83191306506c42f8b21075221aa0eec2fd069a0aa41db916d162a2a5c18c81dd1306506c42f887710d601941d4c0af138229dc2cc8172833300d4021807901de1efc522879524ee475423d830f03322c54141821685770a644b14283861e0ed41b7840883330c3c03c87bf08f605d40d281b7036227044c189a5015a066451883b506de0a0c20341998e520d4403280fb02a221fc2c7884114ee04c42ac84fb14d103be03c80350f2a47540218013148e06641d4851d01de06c405140ef80f200d43ca927723aa010c52380ef08860e0c15d907c888701e401a879524ee010c52380ef061e2c548ea83a9033211e4236801108e615f42f085030b5a0ee4206829900e10ea60cc8a6b0086291c077830f00f200d43ca9277041e47540cf8011002638142118a910e060a2c96b8327036e011420482f706f70dbc22143278026028a0ccc0350086291c03c879524ee066415dc29912c906663ca8079006a49dc1078043148e03bc382828b23aa0c3c0cc840c851711ec23c82f1076a2c720ccc1b912c903be01a8aa300f21e5420f819920c22a648ea80ef14d6143c3108e04833303bc535803500f21e548ea819f0022) (ReplayFast.packedGroup 6 0xd0496e88db145204244cd47039f4641e43818a2713320ed41b992248e073ffca1282fd138a28d44d4810916f91bbe029801122ae014402a851712a91b66547862315151b2e4e8861f14f91b263fc8569147d1ae6502916d15311a9e76b860b1dd11a1e22686868d3b276430d89d28d2f16042c380c512ad1a2e23d846d0ce6073433c4687889236e206fc01b01bd0b1e1c382c6871b0e344b142c788f611b433c82c68ca32a4450a8357147d18962c589448c3311ec0088473002644b43678698871b014c1c645cf93c60d5c4ef45a18e1e1c44400459f953a29d45f289808b372a7454a861b1519166620f86148b2f001c7a245898b1e21722b5c41f1f31014e4b0805312c913be057883310763ffc49084ef0d72130a279c30126e64e02062c41d018a13e2278c41f08361b7436f86e70c062a3a261c30d0e3912ae18683051489110e37586df1435014e03287bd0022004c22187950986014c25581750bbe200c28a8509267225544ab85870aa60bf446f85c68957014c27884c308861e54032847908da004423980130956200c99c84a70a2a14242ba895512ae168c2a985871d5112ae02984f11282106c22f803300ca1ef43fb850312c6255c18ec6df17c9014e221841f20c2083c3ca847b08360044239895d12a6455c02984ab09e60c74351894b0d0205a42accf3d089e3d1a279c95d0f2a106c20e89451996327c4ab843b0b1e3ce422a8f5e89571c3c25544c380ca107c83087f909e6130a29ecb331a5e294c3138a9689e701943fe87f9062e110c39487bd083e4184107820508360044009845f09e200cc4ae8963267225041868595122e247c8408815008e13144a2894b07721d9c4ab85871c66502c0ba8185129e10141b98942898b1a04973444380ca110c032841f20c213144b387e10fce129c26184f1883613c2253c0110026129a278c04f08bd13164b3806508361f843f384c508be013c01980110026258c4a8933912820c1c2ca891f09cb205406744c580ca1f8420f9061098725744a984ab8c42258a253c951267206244a044438fd2259a1f6c043083a031427c85d32931010e0218065148d00d60328035154d0efe23d846d083e106c37a81c90cf2180a1d4cb1b13d908168ab820507510ebe23d950487530ea44b1838da2ae00441c643a992ca01944b083a38e2e107c354861107010e366fe805486c3162453d434f87420d241ef41df8a7a077a066c44d01990a2e1dd828a863300649be42fd8f822c2a16dcb371c210b361dd8d5a84af0a64343418f84ae063a154c61d16550a1e1ad8baa8507006c21440478f82011a13fc393249d09e60cb8d7e84eb0c6c328424b8fea389a0f9c6f303e509061dd8ffc80cb1d2403241e98a7a51ea0efc6d3256106a62298c5a833b19548de41998e2618620c6c48f2ac905de0ba82cc81ff125407f416988aa05a20b0c41529f904c6096934881f7107c83040ef92ca01960778079026203ec2538065053205da032c16100f204c407d84a723aa03bc032847b081606349028f190429063603c813101f605de008801312c61f2c99c416181de01e409880fb23aa0eec253806500260a3c56f9135221e421207dc18d0a3a05dc0778065006a004c0b081a9081603ec1418373014103ee01a806501de06640b0898702ee06a46b9840b02922b7c1b88bd5135203ec51a4161833205240c6817701de01940b0840b033a2b7c2d0837117aa25044a780fb1285067603280ef02ee067492d4161925e106c0088160833306340bb80ef00ca106c008819903be24bc0b0838d081606741b98b1683bf06640c6817701de019401a819f138a06a4205800702da4be42f0419982ee03bc0328035033e004c0cc89c5077206a4206800703be0c3c05041df806a03bc032840d062e27741708131154a11ec2368adf0cf640743118a9a83530a644b3419982ee03bc0328199033a2c5a0b0c29902c105de0c680ef00ca00d40088aa10776140c0d4870714ea077c13281e914320a0c96b8a2f13460e34155851d13020c3405780fb137e2e2c33f8b9904aa0a4c50089d703b6090207dc17701f60ab20f4c18d03d214744c041e98352063403c80351542140c53a81df0e22067c1328b4901de01941dd81e90812385c1a086df0e0e107c20d80af20f6217c4338fff1186143c53384a91222130c2c0874d121e09e43628603151907a6098923901dd077e077803502622a841dd8065247210320d4c0ef006a04c455083bb00ca06a420682e1062e107c69e8615152d06a60988963035203bc0dbc47b036d06a609880ef03520a044b141a9826203bc01a8aa107760194206841f0d2e2a5c18b8d3c831b04c40c681a9153906de14682108353063452a81a90c5a275a0d4c0ef00ca00d455083bb008629540db81a9081211ec278954a836f03bc01a8aa107760194021840d035318b47ad418d826203bc032803500f2107c0c6892f20c22a94702862115350636098818d19da06a44ec89cb0c4227520d4cced194633b43168625152d067623d86d90e8608542d0899c831b04c401a8079154a381431689dc82a3256c4a9842312a904c607791b30262054452a806501de0c6c01a8aa10ca20eec204818d045e43ec9ea418d871e067a0a8c5210a2a04c425582b7233904c60778065006a004c0988151056e06340f4815d8a42)) (q (ReplayFast.packedGroup 6 0x9ee4b080530497107c5a841f180aa014c3f8896081f30ac437f86da80ab01544a8801100264ce407c805308121f441c640f981f2014c0f8857112aa107c20e80790eee1dac125894d05f609ec1a1894f056648dc80386db128a259c38a870f12ae23144b1427b80a603e43b587770efe09ea0f8c0f900a611e423689430aee1bf40f880790efe1dac125894d06aa09ee13d820f12c1094e1a989e08497014c07c876b0eee107c20e82b10db6092c26c9344849711e42368099208907765348a650c36298a07cc05301f2077437981f100f21fac4b041dd8026004499c805512a2099402989630fa201e40ee894d05621bfc81d8807075e0e8a0eec05512a2258c18387d100a64e04490902b1f3e242c4a2894f246e250c0c3835507c5045e3b1821481f325840ee807901f2045c029841f0fd61f6c285824b20c20dfc129439381364e0438e86e3141d094e02a805308f210742398253246e070c2d4809b193e258c4b3894512aa0cac4ab42538022004c99c896312ce253c129894d12624e021bfc1cb12c6256c30d895c86570c1c462424b81f2106c008902283bb01540ee895104962562166d27b1485077602986f303e103e60ee80f903e310244ac40f980f203e402989610fd6258a07cc1dd022e0154029847b0e2e0b3403c81f1192640ec403837f028e110c1c980f913ce28f4544866d074e1d8c3c88a290e4e085c195916d10f629fc43193b50c36284c0e68a7c87270774166807903e2324c02984431292045c0a380f903ba0b3403c81f11926015438b80532076201c1c984790cda1d8c3c892210e4e129c43c894f07420caa253c307126a246481984a7146a0e9c3d085810b0e031451344a7911624d41d083e10686129c129940a894f287c04f8a6c8727014c81d807900aa11e45248393028e03e422189e30cda1d8c3c8922114421c9c1d6832b10f224d4a058581018a0812221c4b7190231f470482211cdd0e4e02a8053083e10741c990dd13c612dc64042cd8e2e015402983c1088640ec3e882cc83e3045c02a84a7013602644ac89510f7a014c183818112aa253481989450dc6246491b90190b22253a0eec0530de607744b1895900f201543e8895083bb077402986ff1299077602986f312c61ef436e84f2822f004c0ee81f10ace01540ee84a7038a324c029847908e640ec4ac894312ce045c12990db1939045e20f841d21ba045c36d456792b2077400980a300f2014c37e84088a1701544a8444380aa014c1e0903b041e2a0a166c20f148507760ee80550022004c4a889432672061c1668c6519250b36009801126720b34204807900aa25444a1818700a611e420f841d08e6437481d90db12ce094c0748c9c881301544a880530f9225841c0c6bd12cd0b3602a895100a61de4379807904971f444b141dd80aa014c23c80110026077407c8883244625444a19339030e092c4a682fb06aa09ec36e86fd199a255213dc01300224ce40298479083e1074239903b0db6259c86d82530d09092e00980112672014c23c841f083a11cc04e86ff12aa40ec36d855512ce436c1298d6c83bb03a40ee42059476161c52441dd8c9a250a02ac24b00a60e04204830f00aa09ec20340558496014c204830f059a259c1c0820512aa027402a81dd128611e420e847305de0ee437893b3037a251427c85670b12255a204c1dd052a01521c0d26300a50a56009905280ab014c10289550dfa07744a1824b08f63f1420f841d0816045c14786db05ba0152147c2e505e21012125c05304f6092a08bc47900261cf43b581170c99092e132805316920e0437e903b12ce092c4b08295051e01e43e2867d12c5092e1258958876b49bc54142bb8de640ea125c24b03ba014c14782950702159c75d83851fbd092e0cf82050022299c28790670a7229520eec05300220e2c0ee862504ca110c5a482bb04960ed455b8409062e142a15dc2bb12b1110e15d844300a5189615d81dd00a60e2c20584438fea25621dac38b08f611e4236841f08e60bc41da83b91abe488215dc44300a607741c0838b0ae2051c13d838b08f201e4205925f0f8a0c6c15d8a9c8a1701448ab444380a60e2c10289670fbe1cdc5748954870308144aa41dd92c2065c0d880530716046c102847908e61fcc4aa81dd128a2ba404f85710e7a1cdc4a69041129e259c2d489490b160d2c34242f5883e10746a187450e26090437d900c8483107c30c8610840b081402982f504820e044b0438d8de6258a1c0c0530e6e1c440f7841f083a083c34686db12ba1bcc69242f592ce2584029841f08360bd437d8b4285eb12ec17a838112b2067c10281ef0836004470c8150856b067c15a851b02a10e0603c80530f8a07cc4b142f580a609ee3f9896084a71a5c3124205928e08144b08053052a1fcc3594205928e014c23d841f040a41843f98fc5204108164a3861904a6081418b805308f61f7c7f0420588f6107c239829504f63f5207bcaa10d022a52077c2f505d2382202ac2e70809014e029894712c2014c8ab801100a2015428e852101de03dc4018ced070103de029801122ae014402a850b01c603dc07985210a3a259407787bd12c208143f4804508861bbc1c6847908e6168c185871d122e246443b88f10e421c0c50882fd143d1c8623c84730b4629bc544893913720ee45be840501f2) (q (ReplayFast.packedGroup 6 0xbc42064347876a2a82166c2cd100e01e2168c1ad08090aee02a82b5883e1c64599853d1a5e418431389d8850b0a14544836113890a1614289b90b0e26da142c58b0b1e29ba11ecaaf291507ce11e805481f3107c20e80f88337107c31686210336275a0dbc2b706be173a0cdd0611529061e10681d48173015c0f68ce281371bec81d405580aa293c05c8a3714aa026c0cd8a570fa20c1c03c80990fb629640c381b7111a246c2ca41b78022004c1a783e31f3e288c1a0835d13661d0c5bb8aa8830f296451b8a57060e1f44029847b0022004c0c38181155226cc2ca892120560d3c511874316ee0df493c4099946e293c0cd8a570fa201e418380110026200c0db81870302062455489b312ea026491b8a0d0726288c81f890a836f29741d38a4f14ae1f4403c8307041e014c20f841b083a0f94446891b2066292c37e81b703e61c5470490dd18fa0a5c30182b483e72224840888d1236295c52685870d6e1c720dbc37f036d066e51b809d14ba1f241d382d100f21fac52c828506b60d5c49d89e5141a40ac0e381f313960c0c1f2409d841e027204dca55041e02e402a8345013602763f082bb0085026e02a80b914aa0d1451b8a4f14ae1f4418380790fb6296413d83470b2a24848158355013626cc5ee8357013a283204dc055149e02e451b8a55068a295c3e880790fb6296413d8347060e16541aa891f11c6246447886df00a611e423684110022004c0cd809b0af62aa42ab835d0ec2172c2e38e950e561cb424692930d7d0d560088013030e026c554434794ae296451b8307149e1f4452585532066247c4718347030226cc1f68522868f293c20e85c70b024dfa13dc52d146e293c52b87d100f21f6c52c841f083a09ec1ab8349141a288c382900684f7293c52b8a370fa201e43ed8a5912ea062402992c9190a09ea1a2c20f146e293c20f841b14ba1f241d38079068a295c4018307068e0d544ba852d03121bf41f0888d0a56246c70484c30dc2180c5284355949e29743e4807900a611e420f841d002211cc00983551496026c2808aa90b4629340c385871f421a144d990dd033632721aac307074e1f24008801320663b8448b8921155240ac8348181136648dc3998a22868f293c52e834514ae0c1c3e4820f08f2107423981b706fe292c81989171ffe0d1c04c8a0d0686288c91b85a9136624ac1f78a4c868f0d0423c846d0022004c554857706aa0d641a38a0d13ca288c37f866d0ec50dfe0088013013602745548355141906de20f841d0022004c29686fd0a561b6c39e8a2306860d1c0db43458f9201e43f58a5905a20d6c1ab834913ca283451181c7139609ac10689f685a31f2403c87eb14b20a1449d902b126a23c43948fad14960d14965818905a10d1618282d18a3225d2142d413008e16042c389b3018a29320f9c0110026061c0c48aa9013225d20dbca0d013e2aa205cc05500a602e405e81b707761f7c7e08a55041e40ec37e86f30a5906de05c8055149e297452a87f300f21f140f98a56817b014c14080bc8173296403280b90fd2295205ec1b700a502e652c806500aa02e44e58151017a294a0a8c15114b201941428a5d149e29342c38a590e5201943de8a570ffe0c2c8b6859513ee245c1d88c7682a3296452e872900ca1ef4527815114a60a1452b87ff061645b42ca89f7122e0ec484087a1008e160406289b2850b1fe4120415194b2019405ecd7b0ff2295205cca5914ba1ca403287bd00aa293c0f7831714aa083c3fc80b914ae1b7c0a880bd122e4204262804713ee1d9c4d940bda702130c5068975017a01120a8ca570dbe01943de8a4d02a224dc48d88c90b2a4e0426182d1141a25d499e809d1495054639480650f7a014c262815104f727dc03489b280ab015452a41f19692099420641518766163ca08405584f6272c1428a57061601543de87fd0fe21f9c51b8a5914ba0e9c36f871d124240ac4588a5103e2054202ac27b050a295c0328a5900aa0ad652b89cb0c522942142c9cb00a6083c20f841d00221c3c3fb851f0a0a01944ba8057149a296418480af0e1a1bcc81d86db14ba1c9c39e8a2305560eb415a8a37068a0a1414889f713ca076ca268faa868b019452c870f041e107c20e86f30db61cf451186b50cda1e0c4f2826d068a31f215ac053053206e403f427b84f6295c3fb919300ca296213dc1ef01721c5c055806514b2015459940ab83de02e4029841d0f7a1ff43f887e70ba628dc52c8a5d060e1b7c394871d122e4204a0984c513ee01a44d9858f149a141c27d84f912ea292c055817d207107c602a8a5900ca1ff451b826b13ee45b4650415187be0d6c1ab89e5039a283202ac053041e1fc437d866700f240ec52e87c7146e0a640dc84b880a725840f8805504f605444aa8961041e014c37e903b0a1607c459f807884f7144415a4151897607c40cf827b00aa0dfc28f838102a10dfe13d805506fe14141c683810976142c0f8819f00f2256c35884230f8e295a1c6c1f100aa014c20e873720b90e0628581f100f22cf44b080530df60e021bfc27b097625840f88055056a14a213dc0550a361474029837f04f61bec4ad427b8a1625840f8807900a6107c20d827b0f8e2d0c547427b92c2083c029903b04f62a4a1bfc41f0836004422f805120c237444ae42fb948a402451f86290e35) (ReplayFast.packedGroup 6 0xb8480e8d42864711ec236841f083619e47f5431b806a07cc0f8851700f209d403282f50ffe11ec20f841d00260c6c38090070142073410a431b83e202f417ac515006909d601a807904ea2a8c144c51503e109d603c81f3006a1c5c15d827504f2276c14482f5062f18a454842f580a609e414c8479083e106c2398feb0cd61c0422f837f09fa0f2c9ea81cf013e101c20289a70fd2068449985a3050a2172144c03508f207cc03c846d0af6027c38b82bb04ea09e44ed841f0836135c3148a910c0619ac0e7427580f22a7a0f9c0350a22143c15d411780a6004c08b82cc81bb401c10b40458a4e32f40624035806a014c13a916b00a611ec8f3804505ea00d41dd80110026422c20282e1062e07ca022c47b00260a2406e80452a12029a13ac079051e09d417ac053035a004c0d980a2851f014c23d846d05320a3433c4275806a09d415d8279006a09d403c828f0fd233b403289db1546188c54c428f806a09d41dd807908f611b433986792386107c0098d430c2a0b8420282c7014d00d603c8053006a0a3c3fd87fd0576381c1208d42859b004c052828921c50a3e0f8805308360a3c149c04b08bd0a3e0298013022e01e41478053006a1ffc14c8479083a11cc00980a501460a241878a5b080a16a41778e44851f01e400981e7814a00d43fc870f00a611ec23c801305621be48ad874706de028c0d681e68513004c87841e78636014c00994b9014a1be4345898905161014149828d03a1045e0d680a2817b107c2cd90610e8902e620f841b18ad026e0268293041501e6029841b002602e404d8117017a079c03c83c10a2a117c8128e9083cf02f408b809b01720bd4166926104a6079c70485150ae5088e159873d0479047e36c86290c3e2a5a05ec11f0716014c0d680bd04ca102c147822307020e44704422380a6047c0d680bd04ca12e205ec11f0716014c0d68b49017a102c1478e09000d047e08f81e7851202e208fc0b904460e3c08b809b068e047c03c83a30646079a08fc70f071e11e43bd877d0fde38245a4888319260fe408f8add00d50d1e1c7811701360b341a380790ef61df41c083911c1215244d1439185ba2d241328404871f02e4029841b00ee117a17ac0b904460a265698252844709e4336866703a1045e05c82890a36045c11187f104ff071c0e68744844702e428d81170a1e147404d8053002601e405181af04fe088c47f42799c0e014a08bc013022e02e428e850f0145045e13c87ed0fe20a2437f856d072211ec08b82b108f611b433b81cb05e909e6144856d00a606bc1c880b9013611e423980790bc21e3c28d85030b5a09e447f86671c0e07421bcc62915250c7e522826d13b10a2605c851d0026143c05242538836117a11ec70f0de6456a111c38926e105a67178a2104a6282204dc05308f6026c3ed92cf042219b4818409b8172014c703816903f6026c3a241fb8022004c174820f03e71b3c6a141698de61f6411140b980aa0aec37980b9291a40ea05cc0550a7207cc15d847b002211cc05c8057232603ec18f869905761bcc387915b00aa1d2482d81690eda382400d8cf32ab6088434a40b981e602e20f9c0b900aa014c03b823c83e307cc05c807700a506ae23c84730f4a168a05cc2bb00a602e403281ab006a010c13a8299153d06ae15d86f3035602e4008872500ae07ca0d5c0b90576015428c81f1035607ec338866d071d07ee029803500860a3413a41ab83e20aec23d846d03561bcc37a867a83e302e415d828903e2010c37981aa83e30aec28c80650e1e015420f841d03e21b6c2b486f303f50a2636281ab85760c8482d80b980aa0aeca46870f083e107400885390e3e1b6c39380b91c1206ac80282bb0caa015429c80330f7a014c23680fb0392072c02483bf26961f846638169036e09dc5538a99148e26143409013140a01a44e1427780a609dc1448a1f142e25c4340901313e601a44d742898dd63b04998875e84ef282c4b986eb05fe24b20dbc277148e06dc505427784ee28741a989f084ef0d6c2e741ab80aa0aeca46870f0172382420f841d0e3e1b6c1bc847b08f211b433d86730fc21d1c1be833d27e2051a05cc2bb0e1e0154a46841f083a1c7c36d853900a6106c008955b0c060ed40d587e10f461e9c1d4861109720a2413b80b88357014c0d584b900aa14e40298011052e40120d5c3b5083e0aec02a871f0836180caad853900a6004430c8241075205a407b84b9051a0a2413b880500ae144c0d543b580aa14e4029841f05761c7c20d86032ab600443f587d90c3209040b480f70972401413e85ef13f90e8e32a807908f22d240f882eb1926220c63583db023a264a191c70f0de6107c20e86db0e7a1e0c191840a86f30e8c1bc82ba8747015420d933515a60aec38782b1083e107437c86db08f611b41d783a3039640943b4867a875f004407681c700ad047e08f806a875b014c14882970d560dea1d1c01120090e4e02980130bbe200c0d981ad01410aee15d80550022401429c42bb8576072c02a82bb00a614e402485eb0026029405084bb0236402a1c6ce5f249a28741ad8a0a852b0a541b9828b08090e0617882e71c110a5602981ad05290dfe173828a86f717340e74361939a28e413589f886ab066c54e434f8022004c1bd81ce83e30b7417381f084971bec12542e585ca)))) (q (q (ReplayFast.packedGroup 6 0x440f0900480cb45443018064834b0d5452a419b94aa00d420d8d05089e342a0bfc71516f1046652a811922b608f437d82b4823300d40cf841f1c12295402a805308f2106c00986c50e7a1cdc3b593350c061864120806500fa03dc03481138232044a07bc0f7140101f601a841b0ab1019620d933500a6012405e405594aa00d420d80551a0a019420f80110336069403e93351d0a2a7407986f700ae456c830817f152a3fac30e8a8c834b00d420d80551a0a019420f80110a22144c15a933500ae1c047f5817f22b501f601a841b00aa066c6828065033e3cd454e86f709fe456c0d58f390b722a0a02ac053083e106c02a8519266a012403e80790c2219a203ec065006a106c02a933501e6321c28c807d22b5015620d9335089e01520bfc035033e11ec23687690cf2072433940558022015c2368065006a067c23d841f0836342c26f915b00aa3fac3b4904e821f004c20291c3070e028202ac41b006a342c03284df22b6004402b80790ad6015454684ff055101e601a8079033d01f638082b480f31e8c30c4065806a106c6838a55089e343a02acb5b14e900d6029803500aa01340f8405584a607c2022c27d1749010e4518440806b0194022807d00aa00d428d8744806b01e401a8043008a1684032841f1012201438f80bd0c2a184417487a322b502f6546903d152901f622381f0808b011414480bd00fa004c8b3407d80f211ec23c8035008a0274107870f008607c420d871f22b61d1c3fb850908be11b42ba87bd03ba01f40f68a89150e29bc49c89b880fb01e401a8043083e011404e87f7017a11e42368575083607c422f84730a12168c23d820f0e1e1c7c8ad874703ba01f408786110d5218540ec88e7050a05fc0d287bd14da273451c8a5f06c227e43848303015e330c20741ed80f200d4021841f008a02743fb80bd08f211b42ba841b03e2117c23985090b4611ec107870f0e3e456c3a381dd00fa043c30886a90cfe239c142817f0e4e00cc0d287bd03da1e745248aa713ba281c2a9826b1dd907b649b8837019d043e4de8a99153629940878a7e80fb01e40f8841b008a142401a80430fee027423c846d0aea117c23d820f0e1e1c7c8ad874703ba0a140098011017a032c064817f0e4e00cc39181a500ca1ef4302807d0cf608340f682f9073e033c41990811ffe1e845368a7b151250944e2407d80a6106c03c81f108be05fc0098011008a142405e80cb006a010c3fb847908da15d404e847308f6083c387871f22b61d1c0ee80c9050a07ec03e86050e4607cc35741fb8c0a01e401a8043008a1fdc23c809d08e607c428485a30e461c3c107847b1d2e182c75981f3a48e1a8a0eec06500f2014c23d846d032a07720bfc07908f611e401a8045013a083c387804303e2106c38f915b0e8e1fdc22f846d0aea02f4032817502fe07760849275000e051c1be867a834b09e40f840d39526187454d40bd80f200d402180450fee027403287bd03e214842848515130a25ec4c3897d12f225dc374855305fa1ca449385ef0eb90116032805308360aec13c845f009607cc01a806505f60aec13c80d3006a01e4021880319da019402281890d9629fa022c0450576019405e84fd03b902f601a84ab0576106c22f803300a6012c0d280790086200c13a80bd03f6247c53788151c6509d6032827483f701e401a80430f7a02f4332891f06820d241ae88151c664bb45138999136e1d0c5bb41a580ca01e40d240458576014c20d845f009600d403c8043100612ec022803300ca1ef40fd817f09ca247ca108275823e27620fdc2bb00a6106c22f804b00ca07ca069c2bb00a6106c22f804b04f2019406981f3930625f4314896c81a70aec03c827900ca034c0d2c9db062e2a8a069c2bb0a1e09e403280d314c629a431489cc81a700d42558053057609e420d845f0066012c03c80430fce143c28181a50f7a07cc5228aa514ee034c39483a700a6107c419908125aa19fc3088a9700d2131450141f3857609e4281806503e6273c3148a7083e70aec20d845f0dd201e401a804300661ef45f241a580ca06940f98035095601e402187bd015a07ec0be80d51076248413a8a6915462a9449c8a7684eb01e401a80430f7a508405e8a6a83f701e401a80430f7a28e451d8a47127229220f9c9bb138218a44d541a580f200d402187bd12ee260c4b9898712f20cac4b5406583e2111c2f58065023648ca032c1f100a6106c22f804b00ca0c9a089c0771899019620d841f1fd61c0425d85eb00f200d40218053083a07c4703850f0a2a200c40481fb0e22401c352866b22b6073c3d28901013e019205ec079006a010c3de86df09861c74183897280cb01e40f88447006a0e642128fe5116e128c03581a5203628ca01ac07900a611e4236841f083600d40f9827500ca02f414c87f90fd20aec13c851705ea1c047f5845f06fe13f433581cf061e027c2bd811327aa101217ac0bd04ea01943fc82bb04f200d417a809f03a50bd60f9827500ca02f43fc87e9006a0aec02985170836117c27e847900f211b42bd8113088e0a6425d847b097219ec10c932c822711e423985a300661ef4029801302ea06841fd8285022621744cc89a512d20c342778e32817b07c417a80bd006a07cc0f88053063606b403c827500ca0bd43ff83bb06460a341c3921b080a) (q (ReplayFast.packedGroup 6 0x34c04c805504f22754125811e81ef015413c821917b1034e06980f706f61d1207bc27900a9034e13f8035033e1ef454e924d1431027699591cb2a69026e00b90431a2d026604d80350836034c02c8099013a34f40e489ec8137027404c860500aa026c13c866b19ed026e04e809b039234f2050c0550026029c28b80a081c711ec23686fd0e0219ca069c05500a6107c20d80130caa027422f85cd1fd63a42062c9db04d6291a05cc9dd04d6292204cc099013b181402a811f04f21a7204cc219006a067c23d846d013a07bc04c80b9018a19e49a583ad06260c7c23d846d043219e401a819f0fd24d2c1d68313170e0d3c10d8e5a818b02740f7824b1a7902e6311809c815700d40cf877d0836335c66c8e08813b086402a8035033e1ef4029841b0132026c107827904960eb4352845f13b627645c3804b0dbe25b4261891911e2195410c8035033e1ef4029841d039e4efc393875f06820d6c1b189c913163c7418782d0813700d40cf847b08da107c20d841d08e634f433c86fb0efa072c04d93290c3238243ef900702d2335a04dc035033e1df4077805500a62e1c72d8e0905660b7404d81688133086403ec05500a6381c1bd405580aa00d40cf807d017202743fc87f70131027602a841f013a41840f7853d0496027402a807d14ae00d40cf80ab00fa295c04e81ef083e418429e81c90396283418089e514b20d7c05c8a5d206a293a05cc07d00aa107c04e906100a60a5c0f78035033e1ef43f487e10fce1f6c51b853d14ae09ec52c8307039201247f486df13ca072c0f0835b141a27dc15c8269106901f602a841f013a41840f780c5006a067c029841b083a4cd4227804900fa1fa43f087e70fb614f429681c90e02072c80381b7072e3bfa03ec03500aa014c04e8297083603142278d07083e4184107819f08f611e4239807d0fd61fdc38f915b0e8e02e406980590d5e1a8c0c381c702aa00d423c846d08363bfc9b08bd313e21d6c79b40d3817200d40cf805500fa1fac23d841b018a113c3fc9335013a11b433d83af006a106c683841f20c207bc06982db1dfd034e328861d1532285c1ab871a817300d40cf805500fa1fac107841b018a113c683871f22b61fe404e81c9039606dc3b78efe80fb106c01a80c5089e341c02a841f013a41840f7820f033e14f403e8e09017101f620d809d03de107c830853d266a03142278035033e072c1c982071d0a015420f809d20c2106c0f7853d0392349c01a80c5089e341c029933500924cdc14b820f033e1ef423d847900260284052811b097613647f584df1e6e1954352915b0b7e01f4393874729260a541c688b504ee158a04ec41b002202740898055006a067c3de89cb14ae35ec3148a5314a245b467693e313ee297433f86a5076202e42e68a59141a4b548cb8936813b015401a819f0ff202743fb80d301330d1404c40d38836045a062c055006a067c20d801101ee3b2c06280e319da034c3fc87f702260d12069c0c508360044089805501c633b48b680c501a6195420d803501ee3b2c4e58a5713ee18a41358a51146e02e4325815081c703140718cc50836031408bc0110227401499a40e3818a03dc02a80d30caa1abc20d80351d96343c107819f08f6004423987f9013a1fdc1a286a3266a015c39180e3248d031607b805501a6195435780c5083600d4687820f033e11ec23c841f08e607bc83081c90a7a1fac3fc809d0d461c7c705915a81a7031401a841b1a1e3cd402a820f033e014c20f80590d4a19ac7048f470c22182c5298a8b15324cd415a862b0dce1fe404e87f713aa29040698a7f009225fc1828189111e0d5c1d78a16818b106c01a80f71d963cd402a819f083e031402c86a51e8e18443058a5313d6044c4ea862d04da2a5c3fc8a40822700d420d8f35083e067c02a80c500b21a943088f470c16294c99b93351a1e083c7048a9913d611b423d867b0f7a014c0248113152e1fe404e8a411536072c1ad872904ed044e01a841b1e6a067c02a80c500b21a947a3860b083e18440298a53266a01244bf8d0f041e382454c89eb08da11ec33d87bd0dbe130c48c88f1006a067c7048a990f7a10749df81cb0e4e285c1af875e818b106c01a80f71d96107c32a80c506f615a4830821f1a4d031620d803501ee3b2c02a86550d5e343c79a820f033e014c23d8479083e11cc0e881d503de4184188853d0fd61fe404e87f70df20d14351915b266a4cdc0f0874700920ef417c80c50c3a27ac32c8a98818b00d40cf80550fee1fe404e83450caa1ef469789e912fa1b2421d821d202629c44dd84f7018903de01a8055033e014c14883ad052e074206ec12904420182032c9d9140609ac522405594aa0d540cd805514aa00d40cf805308f611e420d801100261c3c38f87230a3e14143f187ed22b64cd412086190e8e015c03e80f703c201a41de883880ab015401a819f02fe066c08c81a50e3e456c03287a705162012032c41f00aa05fc0cd8035033e069438f915b00f2184452a807d08f6107403280dd01ed019620f805502fe066c08c8035033e069438f915b00f2184420d8a5500a6044c402811700ca1e7a08bc0530502045a089c05502fe11b40cd8119006a067c0d2871f22b6106c52a933508f24974029841f083a004c80387a503b2338c29280c50225076620d8a55266a) (ReplayFast.packedGroup 6 0x1bb4535405380261ba43738a628097004c36e80470e1e015401a819f083617cc8ad8045151a26243b48515153e1ba453340458026011c02a86ed0a2a299a009c047006a067c02280130fde1fac5214013808e015401a819f0026012c02987e50a2a079a029c045148e014c023870f00aa00d40cf847908da107c20d841d0a2a146c38f85090aea28e451e8805147612a42a990070e1a130479b8d131a22288445f915b0e5e206c03c86090c222902029c04700aa00d40cf847908da106c239851b0ff21f8451e8a470a2a14242ba8a39040a168c2a98f4a8097011c2908054808b01540228303060a09e402380550a4225b2022c04b008e088c02a805308f60164026804480b3011c01a819f0fb21fac12083c9017a011c37982230e1e00d40cf89890ed202ac33880f902d1012e023870f00aa00d40cf847b08f211b420d804b05621be48ad80650a361f843a385150aea01f402c8e0f047e004623c8473008e0154284852108f60ac438786f922b61d1c18a80530022004c108833b00d2032473d407d808e00d40cf87e108f2015428d84730a12168c290851500a6094c13c82b10e1e1be48ad844708f6106c00986550ad201f435481d104320ddc10680a30d46046c302833d01ee31340208195050a476c7a1407d80a611ec93286ae80cb012c15880470e1e1be48ad87270792015401a819f083e107428d8509100a06ac03c900700aa011c28a851b0a120194386841f0c2211e42368575006a106c03e8f4f1e7a347c7aa84eb09da02642d88f46813329fc514860f0c1222a203ec055008e145428d850900ca1c3420f861108f211b42ba8521006a106c54a860b0c0e18346818f391e6e01f4514897b14c20e8405794d480fb00d420d85b11e69019620f861108f211b42ba8035083629e452f8a6f14e6154c79b860b1e9d0116022821680970154023801302b9011e02a809900fa019401a819f01722004281841b009611b423d80470ce6028438993e30f46456c36e851d08be00cc3de859e8173012c0238035033e107c35286108133012c03e8065006a067c4048ced1005012e03e80650132015401a819f0f7a014c20d8a971532290436f8307017229fc22f871d0066012c48f897f102a06249768e33137a0fb453940b981322a5c0328a41060e00d40cf87bd00fa2a6436f80550a0629cc38e891920923af42878a648143011c32a8035083617ca03ec065008e0264055807d1482028415882b3142e0d0c51640a1813201f40508a7f008e00d40cf877508f2106c2398e0920761c5486d8a9b14e6161c68c40a1813201f401a819f0fe22a5203ec047006a067c077859880cb011c01a819f00ca1fcc077807d01f640743a2407d806a067c03287f301322a52032c047006a067c23d846d00ca1fa433c867300fa07246a1407d80ca11b423d8047006a067c3f486730d160eec388828f083e004400980fb0c221b3c3d182e922b6038c0508053035a0b1c91282cc80cb0154029841b0526011c04c8035033e1ef420f807d0d161a943fe861100ca2a5c54c897f14ca29fc36f84c32096035a03ed19d00cb011c04c8055006a067c3de841f0836117c019850f09fa1ffc3528611152e2a644bf831d14e5011e02a8053083e106c009845f009601f402381cd1fd60292023c05504f2074c06980470e2601948b6847b22c203e2032c09901a6015413c803508360164023845f033e107c30886a901ee035403280c50d710196032809901a6015413c803508360164023845f033e107c30886a901ee19fc676916d0f7a13c405c893712361c7418382fa817300d40cf87bd0172281c4fa83a725a902e601a819f0f7a02e439492e680cb0264069805504f200d420d8059008e117c0cf841f0c221aa407b916d00c9035603e805500a6106c069804708be012c019801300221b3c17682e1006a067c20f86110d5219fc676916d04f21ef43fe80d513b22a8c4c18a85154a280c184872925ce24dc41b92ed1382068408740d580aa09e406a8a910c52276a06ac05500a6106c22f804b006a067c13c87bd0dbe035438e84c3061625b206ac0d3006a067c3fe807d008e45b4009801100aa1b3c04c80530836117c20f86110d52012c01982e105e619fc67680d506f2314a06ac91f102a245c8408035033e1ef420e872925aa4e1c97382cf05b20ecc2c089fb12de03544d684f90b0e06147868b2e80fb034c023916d00aa026413c815300fa1a3c4e3862913d103de02a8447006a014c20d8ec91d96122c25188b5116620a47dc8441000201dc73280dd19d252b463e4047806a106c069805500a6026422380f713d60a440238ec91d960276245809c808f026454b811315321b7c06980f700aa09e44ea830b0e0e00d420d8447033e1ef423c846d022e0f243fe87e914fe2a6c023899f0af6155c79b8f411a22122c25188bb116642a47dc827108821c740ed83b100463eca023c035033e1fa454d87fd14fe2a6436f805301ee27ac148805504f2275418587bd083e106c0d682570e3a245c8408047137a0ee478682cd1fd63c8208bc0990226014c06980f713d60a4402a827913aa290413589ff022e1a4c35741178132290454c8a9700aa00d40cf8a9b10060e9c28e897f022e060c1ae92c6822f015428e897f00a6111c01a841b133e06bc03489bd02fa3a1ca048e848227))) (q (ReplayFast.packedGroup 6 0x46ea17ec4e90bb64fcc63984d90ef61e04160905b0a4d066e24d819a8177193c05d42fb8baa1ebc8f1421189ba41620f5c2112a4101f603e81eb23e502ee24d80ba85eb152c903402b845600aa138c64704e10bce0ff909e85d33f743d542dd890615ba004c92911663ee445d8907089e122c305863918b248ac341858d0011040e227848b024a040c10d91da85b7048c3424117a4ea373a081c929116a20fc414844f09161054092853325023234000800300864c5c08186090e6a0eac08b42d98bbe4a5a168c5d91dd508263bf8208859b01ec1664105820a435a167ce1d1b6a339c76642cd927e4b9488f849b02b22f5a163c07b25310aeea1d882727f90ae61199302856b4fac6e1418188920602154d311192d0a660928ecc81c303d40708e7a852f16fc14ac12b29090a4e3ad8ad521890a4612d816301310a3e2458451002e0a22145c12f1f350a2610f8ce8850b14c42d88ae1277909fe62c8dfa84fb31646df427b8b7e01e208cc1191bb909e696f8f4e84ef54a49224275889211446eb42718a8a061a136c4990e6109a611a946284bb001c7a64259803231ba12bd2751bf5094e254855f0dd22032125c49b03550906324822d246908fe29d81aa847b1dec1278c90817302e42c983d718f9088e953857484271e0480a41df830e077c8e242118bd63022046c4f7011a0322107c4670cbd08365698f5681c7095407142058e161c3421e415d804a380a07dc029015d0316096910081730f4c8b24085a9a210fa03cc0b9018a369c93a80b9018a369c03c8ad31d0a03ec05c80c51b4e01e45698e850052323c1fc845d040a02142468e97214e401465b81ff02b90216102849b018a02e46d3807915a63a1422e8e990052399c25b8c8f07f213748539005213607fc0e580150bd617e430093c70116021436d92471d3a1e8c2304205817203146d3807915a63a1474c8e67096e3a6c31c90c51cee137407682c5213602a42f58b5480f302e473384b7018a369c03c8e95041a054c74b848d0409083605c84b7018a369c668820583f645d474240798172399c1068643017212dc0628da7191e0fe41028e85003601e422a8829101e33a445a85eb091a016474b8e9d196e1a9412e8c5d295e534c923420d817212dc66881fb1d0a081606280b92382369a0fdc01b08aa33a206bccf500c102e605c80d683e70cd410a41f18b7a52120cdc5f903e10576923819a81af035c24d815d018a0fe40f98da1190200a422e91af09ba40148538471213607fc0e5901d278e491c17c8ce1183d07ce06b815d018a07cc22e802909ba401484d81c9223107ce25b849b09160fe4611807f089e476c08d84dd03e612040f6857f224907ce6d58be7025e009c6d141f1a20e06aa008c01117d507b6008853e83cf00448db41e580220f0a0f1c0112a29031e00880c683c300440f140b7802202da0eec0112891076e00883cc83b30044a5141b780224b020d5c0112261069600890b8833b004475f4187802211fa00ac0110029035e0c380d71ce218e4062815d033a1954245841522ea117473586af089e182c572811915822f841568e6d04c605b424c912681af061c062815d033a19548ba845d0d5e035c25b848b089e476c5c882291d6906766d08db101af113c62c800101ad061e0ae80c5033a061a0cfc12505590676245845d23fa39bc25b8eb7089e55820c3c48b1b5e36846d884b723fa111cab04183865a096c109415d818a05740c18ef724ea36920c1c0c502ba060ca6c8e65089e061a0cdc3f924d2307a0c3c4b7091633a40008c5929363a3a0c1c183089e004424583f929b2322473a822123b6046c5ac812f01121e4c7444185844231f20c1c48b1b4a368c224801b044233a20c0c78702d105fe6578eae82f7052498b417987960e6c1ce416998320864677408f811e4efa0aec0c502d236947468c8902b905a6062816901734b7c06280b882d3006c224816901ae39ba0b4c169003611241fc80d7190205520b4c01b0892035c6d0415d87f205560088029045646441e594a282a700446244151810e539a08fd4af1fe50466318914c822f44e4320402b802246441e58259248e0f0c0154113994e1d5c2de8ae0821f335410a40fba2ea3a5207bd471224903be3248c2a81c71c4c34d40c581c6031407792df004231649428fc3044207bca4e8e8081df038c96f80ef018a008462c8b631d6d03be07180c5004232fc62c92df1d1d038e07180ef1cde03dc06240f98bfe19d207bc01708a22494a9a88b704320884411912118f903be5b180c501c632fc73240e39d86031206bc4b72a690356097912a81a717ac8f640c5818a00cc733807f096e43f441488b503ee116c7ec93e5242e08dc24494da818b2e8464c8025191e0fe465888b5105244748ee8e990442067473b8e8504921dbca2782ad024a15fc74a40bd905222d465840b9a4ea131c6d840af8022468a055c133285902863248216813301dc603407d83ca407203cc4b726b501960bd818102fa05e4581405988aa545a02ac6871dae115c6db4053a27e0632025c0111e5d010e24580431251011e37a84db086d01162a7931e806b00d408e8e22806b425c1564013842e0ddc1084011806a067c02a8047002609e43f587e10a2a014c11f8011039d004e00986dd009619544c480451519014e00980531522) (q (ReplayFast.packedGroup 6 0x2b8c305812f0376045a042c02b09160214073825d1d9a3c0c6eb827504362c9212ec0e7010a0974015812f1b863b0c63e425d910e039c042802b1b6a0c746e140e7997e4db4042802b1bfe01e4224848b01ce36ec6e4821b19dd039e00d812f024a363c0749109233d0216015808501ce0a6412e812b0236049403c8c6501b20a3c074804e84bb0214073888704b90a66766828f1bad0976015848b1b6a078e99a815081cf021432a8006810b00ac042825d01ce3b347618dd681cf0bac015812b024a01e406c80e71e6638fa073c451091608d42739121104622dc25085bd1e66390206ccc351b22056490380891e3e11d419780d901ce078c8bc425d810a112400d81bb04ba08d4aa28fe5116e1afa0ddc01b089200ac2458e47024a040c03c82192a8a227441291211e660e52081d32d0aaa4242042c02b26da02144438dd6810b0b14015848b010a03a409f8f1f015212ec4438ddb1b22139c2998ddf0b7a4cd424f4085805601e403f8ab51b6a00ac22f933515660c7c09c81031b2100ae93a802a809f04bc0928312806b086411093d518f900ae042811b006a03942458033005606ec0278c7d025e048c103953d059d021601581bb009e31f41108f58809f00d40dd802b091604fc02790a501ca3c7ca9e8e1d24860a62027c03501ca0cec18d4035837601e4027803518f9013e19b802a806b01e419881bb010a04ac02788a7006a3304194408580f20214198433b858a06ec45394970ede0cf418f833a867b17e48cd91d90116029219dd49b199d021607684dd08ba00a484d80570bd607bc245844f125222d445d88b3105220447dc805d0c6a000438b8084866f224406e4331837600ac49488b5105200a419880dd18f90cc60dd802b091654f465688a7063604ac08e8ecd1aa6387218dc1bb0056122ca9e8cad114e0c7c0648ed283770c6c08d83310056122c2278929051222d4459800121123ee421f84e903760394832802b043e02743028b4d220613649f985db05961d249a285270cc240942f5876b29dd06ee015821f19de06ec18d8331089e02743058337023603941034337a45a3d3a198c1bb063600ac10f8cef00f204a408e829e865300a4044816f04190a7e08d80ed040e0a7c7818ce71c510a7e07692431e3e0a7a0ddc48b0056087c9ff807901ca0c6c08d81bb040f117426e8e7e8377122c015821f27fe01e408d812f024a2d34015821f19de113c99580290f5601dc45d81ef040e07fc05790a904e6318c71483c9213e06ea191c3310e8d0c6e015848b089e05420e7d3d11209054610f91da805749d40159175066900ae0a8832902a2113c191802b0cfe1abc62c81cf0636007400a807701124f9c03c4335889e0c8c0a8802b0cfe1abc245860b18b200740008ce9043256849078be1009a4f540578e30839f19fc2458c59241e000477e95a082a349d4227832302360544242802b0cfe453445d881123224eb41158649077a437c2f58c3324323164a8c801d03de00540e78089012e45cc2be432d83de54620a8d1c102a107760978c7c82a3113c19181dd00560bac11583cb0c9208ac8a688bb1022182c62c801d002a0cb45a28150865b5274a638e0c83bb00ac175848b0036500486785eb045612ec0148e0d0c9205540ea81dd0d9a15248cf82d6865751ac193c2190bd638b2191c02b063f113c62c914d000244fa015d27500550bf62fe926c809f138c8389363009e5272015c2eb0056470417e8ef91992501403c831f025604a408e8eef18fa3fec712431fa2ea0bac664940500f2122c777844f252222d44148d6300c10bf601591c105fa0c7c1918f93064e2dc409181291cc2216c03c43278902046c6c482eb20ee138c5a043238256049409780791cc20c545b8431f80564704191831f22ea3e4a191c02b2382122c5b8821b19f10c7e01591c100523624175848b089e476c10c81031cc21d940ec8c7885fb00ac8ba82eb00564704a4d8b71063a2dc4755812f05f90c7610d8f58862f137407680a885fb35c4a02420d866e47640134179825604a47934043825e049467886848057010c0158f57089e347476882eb0916501403c818104a500ae021820d05d600ac227892911663ee4245817900f2212c0a082fd1a46541a17ec0e509160c5c674800105fa10fa18bc21904360f2c66c922e82f305e40c0920b1e11060610d812923b505e60ba8317046a1e1c242934b058a05140bc4043841a010c18d8328808711240b4877b0e920604006801b0a9a122c49481fb26da51ac86788bb116608645b285ed0be223747dc804300f212ec08d80e523dd010e24582050172170c3eb87d50c36010c21e8023115a1e5c92a402b9da632b4015431581ca3c7a106c2eb062a01e4916820d063a348c256431d863a333c0aa431d891607eca35821b0bd60554a4b8cfc8637122c0fd946b043617aca4b8b70862b122c18a8329041a097472393ff293632a218ac2eb24160c5418bcd2302a90c567238d7702a90c4e70e8f1f18f90c463c38b9a861b1214a1e430b89a2009c19b94aa83cb07b42bf40c9858a193c11490eb0eca4f449e4832d248e07940168ba3016f02dc06380c8860f1dbca4b91d30029048641f88d1250218ec0904253a9362dc2090c1210aba14cc7f78252821b00a4a588015021a450a181c07f08be2b8a180d1fd0a1e) (ReplayFast.packedGroup 6 0x4742197c01b1d050cb61ea8bc6865723bc03541d584560752194c4cd277d0c7e6018bff0f8e2f1a143c31f17060a1c5d8834b17750c7e1e48bad170505fe422817e863b423c68d431ba86e0e52189c4030d750c46847911485a7097c24d869f05a6307a181cf2300e10bd624681fa859f07bc3d542c78b8616e47b942b587a64d32158c5931dc64834772429b843607ea14cc12f2909056e22e84cb2225055e07992fc823f02248c381bd02b6055c08f41f3845a07ca147c5bb268d09e610c821b04f109fe6738e3884fb12143c3830d114a19ca13cd3ef00d509de2ed848518e60504074827509b20ac49a2845f22fe10bc21c42758bb64fcc63980e909b21dec5e0425d82b202aa12bd3fd26b63a1a117c12f27b108461ed85c10321082664692a10559075e854884d07b642ea0ddc0af028d0136026806a8243022c780404d8172540c7344035814a560413b402b809a075a000c001250a048401a802b20e2120400081bb051e088410488f28243000400b8451091633a40008121037608bc7e181ef04220884a4e8c69004a3c9a117d2df042306ec0009285041203320f6c14101d207b20ddc22f03760bac0908001002e0084228803509163f0c44384a303de046c45b820910462dc401c8129019601e40f68c691ddd07b624084e320ca176c9a2917f03da495a090c48b000211440908887025e4a9403c8211041245ea117cec300010846000828f18fa0826000801708a2122c2518ce9116e086460a41218002114424592a500f200d45b18121025e06160538b708243221c000c44f0001029e074821080b704541ca400981160052000c929030a0004053805b116a20a4004917b0002016c0538185116a20a4004807b0231002601a848104ca2d2401580250242313c838907729e605142fc851d099100064948185014e016c00082571af200940158249290600246fb4001830a22cc7dc88b51052029c02d800122f60482102d20705ea11bc92c84b31e35048603c802501ba045a000c00100b64224053906f0e920924a4b954b0bd618dc32d400189160814053805b006a1084015841500f200942df92b9189e000404e843f088236743048120830b4b7c02d415d8bb20822053c05b006a09945a4802b0376312c96f824902ba3bec8bd84d301160b1409f80a6813b09945a4822f058a08342fc81d480b754cc02d40858bfe0c4202dc0350056122c20a808500b6027408d818500f2097427084e320ee45dc5c285db01d217e49a2910684bb09741ca81251785097608d92070a5e4e440ac8089022231c419c80af006200bc8c4911b189d061608d811d1bfe0e54838854109c6565a066c221043e31f204ec151030a018202dc085013a016c02f8001019a00ac162807918e608a488c8f33072a049413f40d9824a0e52066c03500560474476839480b71954015848b0432016c88c80cd229a22ec4089497293a17ac196409d810a00ac245815100c2017410c8001223209f2042c0350056027404280d903762dc409781231bf250d41ca41bb96c600d206cc0d900c1021604e82eb006a00ac04281bb18961dbc7998d9b024a15fc6fc41bb9f8e00d204ec0350056027403c80d900c204a46ff868916e103665b190f71b79027603c802b006a0214095811d072a3f1c7fd8df8810b018410c803500560c7c7e391191c0500d6448809d08a2122c13c81bb013a43f4010845121f207bc01a808504ea45ea042c09d01b206ec88e90fd08a2008400b80390196088410c808500f2047489094c51c5100d6147803483770274228848b26a2027488e825d053247740dd8b7084bb027488e80d9010a0a6412e8c7d0252048c03c885b1c390a6604e8451091609d413cc82322a909d604e90fd04321144890425d9d8602720ddc12902d345ec03c40d9997e0272061c4b509f10276061802b013a377406c802522f600ac06180d9013a37740128d79010a04661fb8ff882070fdc073c249048e31a4788954b040611dc8f840d9818600ac06c8ddb013a37746da821f2ac5027696f80c3005603646ed8db5043e0214245844f02a2027430280e700f204a4a4d8dc281cf216c05d40d9a4164774061802b1bba36d461a8c31010a113c18f860b0236027410c821b2322192415a826321be1acc4058302819b380c1448dbe8187112401580c3000e45c496f815d1c0601ec224802b0c16117c6778ae515c6086435682631fba0a6a061d1dd010a482c22481690ef6122c0fd86b30655021604282651692033406c80e71a2a040c4438119023601ec5e8893f25ca447c00780c32311046695f8f4e820703340738085004a09e2073c08501b2221c228848b254a01e406680e700f6049408d84a1258a16bc02183f7058e07040ac8e3c81cf021406c845109164a9403c8021116e208c87c81ef18d1036606680850056375c0dd8ddb266a00ac1328b49082a039c49488b51052040c097812501b2370a081c265169201841108dc325be046406c40e78056009496f8ddc819b02141328b49089245c40738103110e06ec066807b1ae24afc9428f9304322b9a066c44922e2006c03c8eab019a08bcad141bba3ba0212081c0e7089202148b8802b10d9039e65f8449010a45c49b6812f01ce06ec5b840e789161124042936d020608640158125072a391c03c807b02b234fc22f8e1b0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x216c027405b809e121407790c3009f093402d804f0f32482c04880b302c647fc12e416380d6086c1158b9c8167024403583d50f32482c0598115a3fe4eb2059c32b16c22f3c0d68afa81234f0c3cc87bd24160244324822d03061ee46a48d4d016502463cc87bd241616cc3248b37045a060c3dc8c0301222d840928c6d01670b3c57d4091835e2bea02dc05b10b6016c861808f890a03ba02dc04f23ba3b2c771834f049a1e643de920b00b601ac1588757025e0a2c46a88dd275a1f543e98f1906a630445b08bb70e7a396202dc04f23ba3b8c12687990f7a482c324822d2786060c71087b905d9013e12687990f7a482c2db804f00b6023c3dc91ff0f665054177839f02c61b4c39384f90bb60242047c08f00b71ef4905805b23fe3cb4a0a821681231ef41f28bbf17522d9c5f983d507b20aac11c870d0166242202dc115009e09343cc82f101221e642db8c0300b6000457d8dc503720f545e7405b8f3216dc24a8c0300022bec6f181a300365214092805a85e300cc22b845f17d1045602787bd2416045424282f123fe3cb4a7a904d197219cc0008235039a0cec77f42f1822a023e047824c822b013c2db824d092a1e643de920b022a1ee4a0a80011e6e3ca445d88dd2806340477f4115809e09342db87991806000457d81b9034606bc5e78b6107aa3cdc0928e37022a3bfa176c125027e2d8215cc0011d9108c603b8358812301dc57d408f8b6e0f8a027c04f0462482c12687990f7a023c19b8799092a16dc1798c27045612149d68e2d01de0efc39e809121b108c615c804f241609343cc84950b6e0bcc3de808f18fa08c410c920d1b7601dc1ac8077005203cc0288fdd2a4e302a118c00d049a1ef490582310f7247fca7a87b3209a505417681630d8a1b4433a82870c26026417881cb077108c620985b70f3205d4601823119fe03cc223851b0a1e140c58995a1178a303c5f88bf9019e2fdc60588b30dc612a441d860701fe1b02118cdbb05163f2c45c8055256d023e12687990f7a482c118808e8573482c1268799092a16dc02782f30f7a0ae48ee8db5066f01dc115833686b31ee4a0a8163180d0cde2428cb915f50bce3de8017094a521445a88bb1052237402f8219011e31f41b183590fa90ae6027920b0f7a09343cc84950b6e0bcc32a82eb23ba0ae46da42f3802e1294a4288b51052017c10c808f066e31f2047c07b15f653d4a0a82a0809f013c00d824d28ae3832027c235009e0f8465683a0809f08d412685b70caa0bac24a87990f7a482c027808f057349d46568077005203c43de91111fba3b240ff946f213e505404c408f9b6a30d4047404f802e521408d942915f6300c03d81b5009e3b32126c24d05720e1c035920b1e8e35846ae82650f7a086c1e08405081a37cc2d7802900ee03c420380f303860bcc888440d80d6482c1ea82650f7a10146f9802900ee03c420385db178d1016035821b07aa215a1c3d0c30572482c7bf813f070e2ae409280e91e3e39521c3d20b1ac23574167d1910ede0e1ca4b42b9849a482c15c848d0b6e10141674407885a101a204c44719fd101600084a5116a20a49ad83ed84363c52167cf0907aa086c25288b5117620a485490fd04e60b3c6ee42b9a41616dc24682a5094a22d4414935b0432225481442a580023cf2126d20b07da4774774408f80f60ae4128824d04660fdc1528f072a8247c401791f5191600543b8808e87df115c84843eda3ba482c0008ede87bb1ee4a0a8d0081a30f74446883701a10f9660194f5178d0f8e3cc955487c312143c38143046641ac8da438f8eae0e3a14cc5bd05310f061e08f7e808f011c7ce43df890608cc9eb43cda37644a439c91be8797300c5b3858f17e50f0e18f83c30fa21f2460743c3863e2f3c3e28bca822716f408981f1a3a2118c0f84113802e006c6e18d85022637721e0d20d1f090efe324822b0cf10ee622f8668876b0a048c842df8f721ecc16f86c520b50d6e1ad91fc848713d4121438187023d742d98f5e8767126c73e422f843608ba185c8f90615096622b825881df08ac077423d8bb208f21d8c4930f0905560db8154875f04cc92f43a192460e820bcc1791d69090e24c8242840f03b410342fb8a8a0bea087c47d021d0eb62428fa4875706dca0241f38ca607ca109c4850425011e22e8046875317dc32243a78e1a22b21d1c70d1f7d0e860a28496873b086c6cf439ba41635f21cbc48f28b90d361a69104872b31fc77d4393825e0dfa1c8c1bb0151030e29293c7018602921c3c38700ce00521c7c12f23a10e3636386d10f190e1e04593be870316f42db8f6686ff38ac0928f0e84870594121437d80f23a4a1bdced70b6e3b6a0eec1dd1db10d465e68b3906a22ee21bcc12f1e6d0cee1ea833a818f12d406343779c6e048c77f436fa92a341a1b0ce791ec90bd67b28f3f05ea3dca1adc51523750d5e22391fd2669031e06384f885e340947ce828681630bc436680b1275905fe0bf835706b65534750434597fe0d14600435f8a862ef21aed11d1bb105fe0bf86c31d4d0d6e2dd85b31d3d0d5e2e18caf0b6e3aa21aacf410b663d0a1a7c34f0b6616f4772434f9dda16dc771434b95ee2bec3df8af8868f300c60087c3178d0d163df8c0286872bdc2798ace867b08ac555433b97722ebc1a68bcc866f04bc76643318036) (q (ReplayFast.packedGroup 6 0x13402780591d4204c434283d7011e03142d784d91f79031609e8f42811f04c40478034817300640884059809a0314905803500b202e434281390b860f5c342813d803604a402e81e9105904e61eb85c31eaa063445e8851037102e605c80011a69031602c8035009a013c9058eb31d16006c24780c50236022466d85eb28a6115c9208dac817309945a482330279016601a826516920134027920b00b204c434280b90272014e094801b00a504e60008f7081733d545ac80b88263430c01a411188ae514a032c787068a1c3c03240599d663a2c64e82ad091e01642d780650d0a048c062d1ab25e10196242878704663294835822280b3006c0b182db290900d602787bd0bc205fc0268065022201646a88f431ef6006c0959307105e20b4442884d1f9604e434283d70eae04c4062819323a2052425d80cb0a5e3fb4910832506ce464415b8339048a00d202cc111009e1ef42f0817f009a016434283d7178e0ed45764059809a013c3de817f0bc20194088920b00b2084400d8053000204ac7b342119e9604e60958139169d0446032804f009a482c7598ea11d523a2c00d848f053255ec3424065809e1ef42f0817f009a019442e8147169d0196905804f009a01943de85e102fe04447a18f7b185204ac00d82110f7a482ca7a8233169e0e2c33a925106890846905823302f204ac5e387c323a1044602c811102fb006c029812b04cd04467a5812b0173014c00b92751bb101667aa8f8f00364a8441488b500b101963de817f1d663a847548e8b055a006c247809080b7561c18687bd0a2223e43c38485241632e409e82e51819013602d804f009a01948ee811102fa084486187bd0172102c3cc848524162f3c79687b3209a19cc36286d126a508460be8799090a1ef49058cb92186102c05c8bce83d321340dc417da4163ba40b88e5507b635846ae85bb02fa08649ad882d109a060c03581b9aa024d320c1c30d254e09f20bec3db0f7a04f4035840b04362e3209ec4850f0e0c3409e93ef0cea07a438091c482e33f448168aba82234774032804d00b6013c9058ecb07b63d1c3de84950f3253dc03f827f0b763f4429b814d264a2122032c111009a016c032806b07ae013c3de85e10b76482c0c185bb24163dfc298812d0eae0cc2088c04d00b6013c3de85e1241647740dc406580b6013402787bd0bc205f490581b900ca1e642dd83dd180501962dd920b1efe3ba4298812b022a4c1c3a4882d109a3f4410881711caa0524065813901124354032811106e241aa0dcc5bb0f7a3b2c7a383db03071e641f2417d809e1ef42f0804d0b76016c905823302f21e647bf8f470a621e642dd801b02562d3c93a8df32546474441687c3109a04e40c8814d1ca905e63de83e518060f24826941521a647dc14e411580364e4a026c05b009e1ef49058ea50f3205e48ee90c30816013408a8bce82f31ef42f0817f24163a943cc83e518061ee48ff904d282a2efc60083491a0201aa08bc32d1d01016e02d85b7009e045c242807902fa210c45d88dd02f2210c45a8829241600049ad90c307d905f6027805b022e482c03c8485054a16dc42188bb11ba05e6a728749077d045e02d82650b6e013c3de920b0bc201e4421811715da22d43cc807f105205e400093071a6205520bccd2302a9045e2db87bd022d049e20580b9178d045e60183e50f7247fca7a87b3209a0f5c1e783c7177e1c9c8698b67029a05f48418001161a21ec286851911922fcc4898bec80b712342db804f2416016c0bc801b022e060c03c80530002129409488b518fa20a465a81268307006c6678e71094a521445a8129105231f4093c12726b5045e00d848d0b6e482c93a8117004a01e40298163025206e46e24117803612340c18163290a04a408b81b9aa2209620c1c01b1b62115c1f7832728a505e602d82b9091a16dc027920b24ea05e40128079094a22d441481831dfe374c094911c830700941198d07074105e67478d231bba005ca4281291e1208cc1d041638466006c2529485116a046c44a8d29281a41d2093c2190741016e2db804f0f7a482c2f0805b0f32044e60194f5209a02ce16f90d280b712342db804f2416049c00d805b1de20a54738405b803612342db927500b652140bc812b023a02ca02dc01b0b6e016c08941279d1e3b4c7a792750256377400b9484822705e42db8ead1d0214c43ab91d0816755ec72e405b8466006c2468ead1b62115c9ba9465116a17ac41492ad25de0822027c04f10b6013c04790c3009f013c02d80b31e863dec00d93c30d0a04bc8ee8ee50436018c4178885045e0c9412e40b3a416013c02d80b302261a1409380011ecd049e00d85bd0eae04bc14c846323a1044e9e1805a81673d2c9e18685008602cc76793f5211e044a059d2751bb2221c79c405b809e016c7a18e511ef602cc342812700364774772821b00c620bc4429145045d02ce7bd8125016604fc55c40b39aa2353c167405b809e482c059868510ba016c10d800100c220a445a811302c6329c7b34113a76e3ca47a5405b8d0a044c02d818323ba3bb20c1c48f00360a62089c85d0d0a3b3c7a592750eae044a059c04f241602cc0c1801b29be50020c1c00124163dc20b1c0591f1d02ce7aa8f4b1c7a329c09288b5105204fc1ae807715710246092948480b7477477a404f80b6) (ReplayFast.packedGroup 6 0x2d5c2fc8f89220e092a01fc01f007e3a8c7be8f61272a37c40148d5508ba002626e91af086e11bc2388008807f007c7c5803f1efa35646aa808e80a745d46f8403f803e011cab985311be2005c7b084150922352c8e68821043620a44398b71191a18dc97b8e52803f014c03e801f007e31040f6403fa1e620ac4118d4b0185007e0238053014e044403580f90eb607dc10e81751c26005c8798fd9025e4334417882b105a08dc7b185ab110a208c7e580ad23be442c2238325007600fc1b5801f1cc50446023805300fa029c0358ded0a6201046f08415256637cc6208c45040a359a07cce131eb902b609780ac81a304bc9e280d481873d946958d2d011d01f626e909b08ba014c07995690bf2029c103807d00d606bc10e80c3039607345b78bb31721014e02380d100a61354068821f00fe2b1c02380530902044456180f921c904460e4843881f3034410f807f12be011c0298481092247346fa8da90bb247b47de85eb1b2a14dc0a69057157e079c9e08df280a7137403f8053043e2b1c6f0837d1eba07dc00b812b0b6a14c456191d115da07240e38759086e146c1a14053843e12448e68da91bda014c2da93fd0a6218dc31c88271be622bc16940d189ba1174219847108de426c8ba8b2d0052002630085f9200a03b485381ff002a072c00480c7010e030c1c885290bc21c3c3f687e30db60c8c17c405385763782023c04700a6000476d4053808e014c06840c5825e4fd4417882d0b563f2c056d52122760a4a029c04700a60004062821f1bca02b400b949b00820a22062c00108b63792029c05301f2014c02380010189014eab9805281f3001c7a94053808e014c068c0011edd014e023800100a603166c58f38816704a4051c39d1daa18ac0c04053808e000402980a3043e02b66f28c991ee1028e24d804700a601fc0008de5043e07dc22d8fd924ce485a032c31121e5014e023917500a501662ec873a80a701e40008f6704f6087c09593fd27fe20bc414846308ca16ac45a93212719011e02380591f063e1c7728d511a9e014c0328ea1011f17747d440658d0a087c1e9885722ea37ba029c0530efe4342029cee5043e08a40298ac680b301647c186391ef60194862868480cb3b9410f8065011e19fc7af860b04520ba45cb40659dca087c7bd8ea127fa20bc2d5805ba9be339202cc04700b23e14772949b00b63a847c18685043a023c6a883aa80b71a143a48f7b1f0604b41e9821d10ae4ff48628def105e20b423385ab1f9607ac2b040599f0a011c7c380591ef6016c0328f830d0a1d6c0978b5f035e2be2032cee51f061a1410e8065011f37bc8e68f5e80cb1d6c0978b5f180205d40198af9035a069c0ca8bcd16222dac1e880ad0b91016e7c18f7b0d0a1d6c7728ea1025a2d7c1e98bcd1dca1a1475083d31f0608746a88d4f028e215c26e8089015e37bc7e4914f005901666cc8f831dca087c086807f009b08a45634047800e3d0a015c059241616dc02d879915da1ef4023904d009a00d4032807f005200ac093840b022e39c2015c7bd011e0f0c1c283890bfe00ac8fe408fa0a2404419091f280cb482c2db805b0f2e2bb43de8047209a013401a8065014645d43de835b011e2ffc1e185f51fc62fec3148b7a8147482c01a85b7009a011c3de904d15da016c3cb8065071a01dc047c7bd06b62ffc1e18d451fc6184c5bd862317f901961ad8064810b056c78082dc80cb0d045ff83c307160e141ba81a103662d3c5da8bbf16ce2c3417f86e5076d014e8ba807e808f482c01a85b7009a011c18087bd00a601942054047806a021402685b7006a1ef4905808f0bc2300402d805315da1efc03f804717fd023e2db803524160c04032c4830f7a300402d805315da1efc3ca81a117fe0f2c8d98f9d0a1217ec218405b8f7a044a02cc3010069014e3de8052809b089c026405381660d1a026c0350d1200d402680f90f7a0f32026c5b7006a1ef49058233009a014c3cc81790bc213540a2907480a7013401a84830f7a482c1198cb90b6e1954175800100a61e1c6528d2900ca41ac64585fb09aa0c3402c8c0d06960fa41f982811a8247148bc909916e9016628d911280a7013401a84830f7a482c1198cb90bc216dc57682330f7a014c1f9828100b20d141ba8dc080b33e7480885fb0ce9014e2db835b063d013601a920b009a09941a084830f7a08cc65c83f70f3216dc0bc8afb179e05d40da81a316262db418283a5015a0342026c001006a482c32a82eb07be1dc424184dd027e03a405184391a82048201ac035009a013c3de80531d423b941ed80590c92430c13c840b04562e3202cc04d00a6013c75080351dca0f6c9058f851e861ef40bf85e11ef6049c1f28bc702564c1c3cd8b4f105a0e2c1c18373109a30045da8bbf069a064a029c04d24160164047811100b6031434280530271016e088804d006a016404785c3009e0fe43de920b1eaa3bd46c183db0036016c342840b0252086c56b92f1290a01fc417882d091200a40eb405b806a013c02d821903050446047848501de0316861808f809e00d43de85e100b2170c04793c3024d023e02787bd0bc201642e18035024e013c3de85e100b2170c905804d011e0fe40be8d19059e2bb2047cf551f1e11548704059809e00d4026920b1d6639b474584b7091e07ea01ac035090a))) (q (ReplayFast.packedGroup 6 0x3d0471c8f351e861d4c092807d2995023e004806b043a0f5404780090f7a48c406f408f801201ac3de878f011e0b54195408f8eaa2f345af81b1180248c41c0808f06a9037e0798b0e80eb0fd41f582f8801348c4004404d8c9e4d74885403f80023daa016c4a5116a20a40008f6b27ea3f1c78a400980064704004802d0006482c0008f3f05ea0d847bc8b65229a4f0c86188b51c9a4c547b64009800600b4004877d0bbe0fec905880523fe1df41fd813f00e9002601f82b9007e000477f821b0002341c905890100120ddc20491da807f484c006801b009a00fc20985df01e6482c0ba803301be3b6c6598ed91dbe07742d885312a3e2c3444c80cf0c7a18fc25f84bd23f1037e32a8334809b482c480865500360cd402680df07264daa06fc29b1e1d013690589011fe2002425d836f219d00b6001802d1aca35a47c38f6524163e343058077005208c407891111fba07fc605909f16d2163c00a80c717e900b690985df01e6013406f802c816b21bc31e863f08965144915832f016a0e8a06fcc6d1a1e353465d824f268a14ac092877d0976111c035821b065d00b603b802d00df04fc0ab402d80ee01342ef80f3005a2bf401481a500de057c0e1406f832e01bc23580ee805b177c0798b4d005901d61168398809b177c09980090e2a1c446a6824f0efa01ac09781111aa1002663381330bbe03cc03b811e8007000c00480479dce000476e403f889e1154764400980ea011c004804d0006164c000803f00b23b6201fc079025616e424693ff290a0a1432b803e80eb011c004804d0006029c000848d2a7a3b22004c04d0006164c004877f000e3b2c2408cbb1692138c0a28c0503c9002603a80470006164c02680091dae3b8c29880de801301640038ecb005211745a48008820f03a494640df9b7211a4a4d8ee880eb000c02680a7000e3b2a026c0030b26011c003804d00ea0334000848d15a236da026c04d22ea0ae403ac04d1d9601d48ba807f1dae36e400b848101be388426a85d91f79037e0668c7d0a6e048c0318827224a21a47744075a2ea36e476b80cd21fa209c7dc9435285e359c774404d81be01d463e804d1cd655ac06e40df803e3b2c0668c7d1dc604bc030875b2ae636e476b882f0b5606a4330408f8bde112c06f407598fa3b8c7348531019a16d4068404d819a14c42d880d0803f000463e8ed903ba1d6c14240038006001c07280470006001c03a801f009a000424680791ba616e404740f980f204a477f404d803e011c2468075000e0134001810701f2377c00b821f0225041e00f8047091a01d400380031952041c6ef8017022746846744107809a041c0018007003e011c03a848d0226046c0f141138002044c1bb8ab88227359c00085dd19520ddc0308b4f1652209c0898b19034201a459c8b3104d62c8c0e38c7282272684246858b0b0a2d8443789050c6e085c1f393f2820f216c026401f80ea007a04cc2c5005208a43b28015279253aa03ac0752486013203ac075008e1234003804d000632a40838ce70226129445a882900c2026408e8b591c51044e2dc8078820f000c00380750002013402381b7005201dc078895f1a0e3cfc1d985dd1e7a2bb400a80c715d6160c204939081332d6473a40758006001c023804d1e920264743802900ea04347a384950c72041c71c811d261e209c7d8908d18bd041e6878083811205bc1854075843e3a1c014806b07a604a4030882f104e16ac85488851f6204347a3915f19ca020c1ce87490bd608dc0f781d3002a074415b808106ca0c9410b8477057a01d471c810702d6470c1a840999a1e177408983ab00823d1c31c80771e6a105468783ab1e8e00a40788d0b2222182c0ff8fdd213e2ff404c8b69046e1614438411380ee17741fd8ff482232d3c5a5858716c103e63bf8d98809b000c026800701cb3d1405fc0011e7500b66e581bd038a0fc40168ff3002a02fca5740c380023cda056c80907761ffa026c003008e01340568007091a000479b8dd30b62023a056c04d0006011c003848d043e000479b85b10a624ef49ff80d1116a01e477f882901ca0b149f68061024a38da026c007003e000c023804d1e8101f62988869245a3d1a026cf35092214c410f8029009a3a1c12b85b5104e22bc43494e91e8d0136248853100ee105410f8d0f07563d1c959804d00d5007e00380031baa384c79a4003815a45d40568047003e000c6aa848d00fa01e40008f691a724ffc10d8b7100520c1a03ec48d00023da42d8807c815b000c023801f015a00047bb848d0002379c00b93e508b622d46748829043601745b8811b02b902b60018047003e12340008f690b6200046f380171a72355422d948519d24a9409284b7040a392203ec4a5116a20a49fa8184807f00141544003803e087c03e803f008e123403c85b910864ffc58f88b5000620a441f82bd00c20374210829e80fb55cc01fc01f007e000403f8047091a01f403c8deb058e023e00b8b1e80fb087c000848d00f216e49ff8b1f15da005c2ec8de2807f007c01f8047000212346f5801705122c7c22385b120e23db201fc047003e00fc029c1ed02822e1201fc5df01d2029c26e919f091a000401f80010b624ef41c98a81116a0a1415488290cae018201fcde3043e2b4200fc01f007e3d8402984e1090235546ac84d526de) (q (ReplayFast.packedGroup 6 0x7c0008f3724163cf42478017052e01e468382eb093205941ab81f727be010c95a415d8a8e061a08fc66f030d02e69ef801d060d010e2c0914d1aae22d410d882900ba0b3c0218f028123005c0778ce8804f02e45778001004e024405c815c804f02e457780268173482c05c811f024d02ae0ac80ab240e04cc19c84751fcd047e0bc811f0f0e14e40b441798172000408f81792786364a0bcc0b90002378c8d592f2823f000405c8dc5023e14e40884169803645348518d568223006c088414b8c9205a205cc0270002006422b920b02f2052c10d80b91e2a09040ed85eb1202514a05cc21904ca123c05c85eb0c9249ca0a5d20b031a24040a5418d83b605e6013800108ae482c0bc8f6b031a086c78a94c9292e2b14725418d804e05e490580011ed6115c87e8829116a4b147b88cb7216617ac6a0818584564eb48c8921d03aa32ac1de87ba82f3000400c8457091e45346ab80b9116a22dc10d85eb1052208c88e8e0d04320dfc90880ae82c7086c7ec415d9bce050e29c9170823f047c0488027003e365c03c91dd0002049c0bb8de6823f45ec048c0270121000e3578002804f009c00f8007004e482c0b1815d0002050c00f84571db6047c03c94330b7222d41f7882904324bc47c881290f0e31f208fd20b00023b7c0ae801908ae050442d8e1f030a164c1bd811f02f20fba0c2c01908ae17743bd91090af105e686780b90432048c25d85eb235231f20b1c1db0287009c0a1801f02c6115c87080788287009c00f814302f2001c0138593003e10840c1d20b02fb1acc01a4179804e000476c80270286164c00f80072416009c00f8019000250dc76f85bd0002047c0928e1e82df46440ea82c103b10576247848d1de9050e0a184e70002009c76c80270002050c905815d091e3b7a0aec01f004e31f409792f1105222d422b84a28287007c013800681eb1aac3bd95830bb219e4835824f05fa15d2013d1dd004e007c22b80f50286000444d8f6f159a50cc72488b510524bc4094815c828701e403d842108be050426c85db01d231cc29682d9204903d6013801f169203d444d80011a72126422b8861028639240f781fd04062aec934882b2afe208c8a441438002115c4308e49023a533a07acb4907fa01e205bc649030d009e96f80f5003e47740b7814308ae006424780b7274622d4867882909764bc410480271d5502de0a18457084201ec05b845f01d205640998313228105be0008f74828747740008f6881eb226c00fc01f01ea024200fc0f5057203d400f814309c212045a48001196a05ae0cd90768287007c07a80011dbe050c2478001196a2d24568959b019905a61159272803f03d400f816380023b620a1c6891db904e60a18f3081eb04e407a815b8002374a07ad2df003e04e40ad80f500f2049c01281770d12379a07ac01f027203d40ad410380f6040c8bd415f8002379a0adc0011bc504e696f8138827b12042a0824a8273007c5a4813d002e00040618f3d266a117c65888b51052447409c8f3b090a09d403c80f9023a1e1c0ad8e368273123c0008ce91a0e05dc11080790272418a0aed21f16e1056e26c8eb0827b007c5a4813d02ae1a2403c80010902135421c85f902b63dd40008d4109aa120492989011ee22b4456682211c96337478a415b800205dc69c8cb1116a20a488e8129023a2dc41068e4882af176c26a824922f6462c0a18e72827b31540008f6b15a204f45b18f68827b0004698817704423a54787813980f6040a08fc48f290903d65a481ec81e71a0c30d87d2810f12042718fbc803f021c00f8090817b03d48a54091800236da00fc08701220ae40008017003e01e487492a0803f005c9058edd196a2d2400f8e1f024a323407988290b2622d42ef80bd02ca1ea448a82fb03ea2e0408bc54301cf495c8cd84fd086902f69de8eda803f482c76e854d286e3b6c08b801e8123021c15c808700023b7c00b809100023b7c2478f25023d024670f80bd1919021e043809100024b7c6f48139169245ec1fb807b187a039a09cc07902ee2d8c6f34131814e3712093c0011bd104868c692ee820f123c56480052909024604381070121045e04490c6820f045c0bb807922f6045c0bb807907ee01ec32a867f0492089415086ad0bbe041a08bc48f022e047e60e8078822f45ec90f8fc7016f0004724831d1961024604880b700f10246166800100f6045c0008017091a16c448e80911c95045ea488f7080570804015868481a3088406840f38b7a1d4c0f840f18c6e462a043c08701e245ec6d292df1bba05dc5b940f182d203c40b491dd25be4a8c4168fcb025616fc22d8f091eae44cc95240f1891e3072043cb49010d02de87492a2810f0004a4e82471a0e5504017808703ce02da03ec67b0efa037a03bc5471ae901be330865f0bd6119c8a3843680a3431423380d0801301dc004807d01e600a403b805103fe0b540aa82f701e10026004806f01bd044e299812526264bca078c077005203c414886490456403c16b40938126074a088c21b1aad03be10d821f16e1037e35a920b0d6501f6a878008809f086c4278060801301f48e0807d001248c4027408f8bd6487203ed57300fa000456980090f7a341c03b923107563ce4118946d1e7901f603e8ad31d9501f62cb808f00fa03cca79407d811e002418a80072462) (ReplayFast.packedGroup 6 0x7560008d5083a3000464a41cd800217120e5c0011be1071e0008f60838b00047c141b980023e2a0dac0011d4506ce0008eca8363000477441af80023b8a0d6c001197506a60008f7c834f00046a441a380023e020d0c0011ef5066e0008ea0832f00046f74195800237520c6c0011a11061e0008d0c8303000479a417980023d020b4c0011e85057e0008f4882b7000474341518002342a0a5c0011a1d04c60008f46824f00047c24117800237ca088c0011efd04360008f8c820f000477240f9800239a207ac0011d4d03760008e9e81af000471c40d380023952061c00118d502fe0008e4e8173000472b40b380023652051c0011c8502460008e20811b00047b1407980023d7a032c0011bc1015e0008f5c80a3000476b4045800234b2021c0011ec900b60008dec805700046fa4027800236a200fc0011b7100466218001804e00b4905801124ea007c22a802b0002010c8708f6a8087009c016920b002249d400f802b0002350422a8edf008623940c081fb26d23c5410c8d36808700b4242865505d6482c24c82130a7615940ef402b80860042013c48f002249d400480270002007c22a81fb096e43840228027003e4e8c45a882925e2046c247801b08aa433c25d94010bd607ec10c8111002249d4016816924e649c416891a90cc600aa013c02708aa006c0089275001201e4870800128023b642f5814b005901166988044803f007c0008d07008b00b40aa8010808308548f48014807f121407a402d80222b4c00f80bf005a2b4c008402d808a007c01380011a0e0044014826500120fe40288f3d007e20a445a88431e7251cc65b94af200a111c251909d0082490c0164051804e000400f804500220994004821f091e4ffc01692431dfe03e405140458022009c1328043801201e201fc001043e007c06e930f27fa3bfc71b80830059009e013801f057100b6061801f8086000401f802d003e0044004920b04f63b740228829116a54ec2524045805a482c0218001003e3b7401f93f504a500fe0008045003f00440218009005a04340088043001201e400f8051000200fc22e8d3100520fe4016947300ca09b40b6826119c6015c04694ae80cb01940088043001201e400f8051000200fc10f8af300c220bc41485ab116a129423284dd263901960088043001201e400f8051000200fc22e8d3100520fe401685b91ece51cc048401f808600440048079005a01946b1801e80cb010c0008065002102468028cb7295d02165c080b880cb45d476c4045802200b490591751ed1010e96f802c807f45d4008402d802245d4016803f008600040089275001201e40168ed91ed2315410f804501663c3a022c01111ae00446988098805b00040088065008a350424188d7005a12244728271010900b6008806524ea011476f800904f600b2032c001008a004493a800900f23b7c7ba8051843e007a022c00116c6004493a8045091e002403c93ff01de033476e40458002004446b8fc7091e004493a800900f20a5c00293ff008a34e404c40458022002403c812b04f6041c10f83970a5e4bbc70f4043a3820042013d2750021007e9fe8829116a16fc252846308ca4ff40958cf48023009c032815b00ca00040288d47008a00446f18481091208fa008c065004e00040288d47187a30e4022801f04f61ec42de8165002202446f5401f80ca01446a3804302be007a021c0650002369c095801f80a211942318027003e010c10f80d680a30114013801f0002010c03280511bc613540698117286a364c61691c726ae371409191a702a1045e0bc80d380ca009c00f800100a2378c26a8481187a30e4021821f094a22d421c84e1105242242f585f9220e0184330811b28890146013801f0086087c032800127fe01e402885b11bca06340a88447008a16f46f587a90b5e05945c091b080a3010c013801f043e4ffc03c800100ca01440984045808a123c0934045822e009c00f800100ca09940218655024e061c022818d01a637920c6c11b02be4e0c6f1415f824a0c6a022c027003e0004021821f00ca054476a84470bd601146f285b1273e378a022c043004e007c10f8ed50c72018441785ab0cbe1b9c48390a9104e05442238065000230ec61b88eb1bc636cc022874f1b8a106420b86c1110244346c991952006057a0c3c11702f316bc013801f0002010c0328da704f616e46f18de5090214ec26a8897023610cc2238150824f0194093411780ca3604013801f0086087c2528117116a119c41490890cba197c03085eb0aa2000403290771bc5057e013801f0086087c137861f2975045e013801f00862c7c002800100ca2b246f440b98b52169c2a180b881a716dc00140658086009c00f82650002019499a821f03ee2b447ec92170912123411b801d06063ce205cc54501cd0196013801f0086087c8798ad100ca20bc23287b10b56034c32e4091922a045c0fa40438086057c0008043004e2d8c6e94043804e007c00080431e76116c04880b929363dd205cc00108b602440fb8d3905d6123c05c409180820242021c0432416009c00081790d123cf20bcc0430d12009c00f848f0086000417582651a0e4cd459282190436192477f927303e613449df404396c6482c01380011e7a3cdc2478017052e01e40218f390b6252141bc81251dfe3ccc71b4043804e)))) (q (q (ReplayFast.packedGroup 6 0x2074011913c803705c400d80418296026200dcad31c1a004c08d85eb24662b4ca4a8154802705c401480db034a48fc045801b0296010407680a90592448c009404182e2006c93a80092496035c0cf814b247e022c01481a501b601ac10d8041015203ac41e949f009201ac06b81310296055404980e5024617aca34404182e249d4004815b00d60f4c10d811d029600a40d282b702aa0b2c160812322460764417820d042d004e15f8012803702e407680a900660794569924b0052069406d819301420afc0e8853300362b4c0149275001208244138fb10c9201020e8c1e90c92004e41e8012814300cc05c81e500d6067c0c980ed015207441e98ad30436006c15b82a7064a028411b804e83a32b4c93a8009021502e65699275001202e4085c1d102a902e65699275249648fc04081db02e2006c0ea810b05a2060c05c41d595a6076c0ddc1d502a9067e93a8171036606b40aa8ad28337020404482bd0121064e93a8009033e07eca30806a82e349d48ba800908ba06ec07687150e1e14a20b7c129009d053e93a854d02ea044a09fd2750a9a05d40898127838e009496f81f0822b092463a41138022033c0898b630295044e06c822b1612482c0c2813101e7005c19f818081b308ac58491dd035a06140d940cf88420364003920b019e229c0d6805502de46447ed845f040201fc57140cf81b2001c00880f30842044c0f18045019d044e00c91e481e7482c1be8b5703bd036606c92df01e647740e340f3804a47740f840d9895e004205ac1770119018e0cd8177024d004606c81950022001c01e8027005b4b7c13f4011805a03640ca801101e6065ca1b80b3024a006c0f983fd003e07ac2ea8165196e03a4089806b0436018c4138fb90a66482c08b841303ea019424980b4822708b409f8cab04b903ce01680d9004e06540f581f3019f05bc2f5933528cd004606c8195005a47749058117092a14c432a801103ea007c067806b045a0484059814f004e16d408a81711ad6044c374863f0c7a03cc6e3414f819e01ac07fc1eb03e61dbca89832902dd03ce25e84bf1035033e209801f0036482c08b801103ea04bc10d920d00c600ac413882b01fe07e47f2863d01e605d407485df032612f425f814f103620cc067822b1609064e00d81eb03e610ac2f5816e829f03a40ba920b022e18f400881f5097612f425f8553103620cc067919104564eb412d8b0715fe467c67d40f3882604bc00d801f0436018c41381f90c7a20b47e5884d01fe20bc854801103ea009c2da8c9b07a60ad425e84bf04e6064c0a794dc81b3098401681eb01b2040c96f827c81b303cc0cb828b01b2007c90581cb043e018412f80d9003e482c0e5821f09ba20bc413882d110a3ec47e59497221601ac19293a70eb60dac01382b71e4a03a405991eb01490a2e06c801f01e6482c0e585eb051620bc2d595210533526c035428b803e482c98681ca81b304ac06c8f25004d03ce0cb8117092a14c4032841516c6072c31c828b000616cc3cc875301e50a2e24a801f0a62087c82b426183d607cc016849904c2045c14c84dd29da0a2c0e5881917b50a2e00f80650926105431c828b016614cc959886900d6209c98780a7004d0a2e0b6854721aa0a2a14cc3fd04f908ce24c807300e20524934800f04660afc8be42918ba60594074931884c300b496f82910166036490581cb003e087c24c864f04be09842e987a90d46450c19284dd281e46948eb814901022e04025901d0871098612f802d25be0a4406c920b0396007c10f8261005604d48a1800f064a01844178885218e4f640354291a416151c6e6920704c1081e10f829083cb07940d7927500590796132802d053219540f28ad3001205e40ddc029040e02640dd4299805a06a40f28154852f1b5c36385f70c5d0a5631c83b082c3182c29886390eb621a40b088cf1142240c2af9567088903ce4378873127a240c07942939c1a09c49df429180c23ebc8af428d96ae071a145d0c500d50a2608e812b01ae339c0bc41239f9e048c97880e48427084c8e24285899648ea140c1f1004a071a13fd275039605dc08b427da4ea045c012806484f7077c012837c84f3066c09382af00f109d610d93a48017042c005952e84db0394a718130830b17fc0b74041845a01020b7c16f005e0612062c447018909ae90580e484cf04a4aa34261803e09840e5419f8256067a130c027005a3484015425d80ea06fa12cc45f0a59032606491e1292d095e3a9804284a712bc07c424f87a61d6c1b4424d9f9a156a123c7550eb6068a06ac75b0442084485e882d08ce3f2c06a42458012007a121c4b72399032632790eb0566032211fcb95051a2f22119d02f00c108c69d2806a82430ccc090422f825208843aa90bc836f41cc950419da9c61d6c47d415d8c9206740ae822681cf1c5407340ab98e202aa04cc1b70131089e1158f2a82072ab408142258a86090a066c0cd21f9088e09280d6843b3c5c450403d839600f40ca42118442018a106c885225d02de2a380b6800300041954205800230a2101c00104ad080600086a683ff000459341fd80020ffa0fdc001244d07d60008c3e83e7000462041f180023e220f5c001188907a60008c6c83cf00046ac41e580023532035c00100d5078e0008d2a83bf000475241dd800235720ebc0011ac1) (q (ReplayFast.packedGroup 6 0x304c27b81650bae549424c80490ffe202405687a508021b6c8bc81990751012603a8015013212c427f829100d605942eb95251826471424c850109ee027c1f88048813f50dc2eb84991726200c04f859d120a047c143409989be005204bc0a5032901262008e7a8053005426a801500ea013427e91fd09b648c400884b102ca175ca928499009202143d287ad01ce466c36d84710bd2098c30b82e122f1005603a81650bae54940269231093200548dd822529661abc0148011009202143ca87a5233610dc2848097008e0a340f8409780ce02340288639002e087c42b90b7079245ba033c2951c2606c2024cc4703ba030c0d381e319a63552014cd6f002b52cc00a80070045005600a81650bae5494609802f232220f40338048802b06940b285d72a4a005424c846f02ce01d427b9231026a038441e872304b1005694d807b0046001c11281650bae549424c8029016e192400a822680eb05942eb952509324c0494386910b4a11bc29785450a8652cc03a808b24ae008c003801502b9022e026923109320acc00881dd0186069c0f18017191a209c43490eb02ba355203ac08b02ca175c94394b300ea48c409a8291012d005611a93bf0029025e11b806b04363f64008409382c601aa045c1650bae4a1ca599231002212ec24c85a50a5e11bc98081af0122005c092805d105a3f2c2b0829100d61d6c0ae804680eb175c0b284990b4a169c3d685450a5e1a4494393012a4a013403a81cf042d01d6017803100ce022c10a82d7056601d4a3b408b845608a425d800700d6000426e813101ca06cc0ce8178809b446412f808b08de2454a1b927f093208a406f804c811712640d5847d01162cec018927f23da407412f839a8117022c93f923124160044003809304d5022e93f923102a6001c045826b032a024e05081b2811730bc0b285d52a4a089424c853b09aa127426786fb26dd020e12b81c680fb097c32788fd202e085a015c02b000a002407a406191ee3c642f2405b84be42ac039802f26864c2c0b9404985c60b8405e4009a4ea0022020c0790b6a0df2016c2790b6a09ea014c49904e1006e07c833f06f9005603e8676800b00a40028175003600a40ba91c1002a0794095802d02aa00a2016c00b000a12ec016401580520054921806a805b525478540138026002a014c029005a00a4020817500fe001c0058011002a01ac0a28ffb0166037c08e8ab8808300540358059002100a69058011002a01ac8ee8029218609040f581f3052e17f46c386b2805300540358011048212ec00884d50bd605d4005801500d6402c08e94c90165005600a80490082007c0ba80290016365c13f4049802a01048ee801e808305d4014800b04ca0f4c0039191046e05ba014c01503e607ac0148011090213840b54029802a0044014868904fd00a600a80110d1200540ba86af00fe045c0c78617241e019200dcad309ba002a00ac34102ea00a4057801300162b4c0588154802700a400a8005012a025c18b400b82b601040ca800b254602e40bc400b8302008c0208013001604c401281b3043e136405480e48027004c03081b28027004c0208048802720bc2d5801b00d6002c098805b0025018600580930261006e0ad800b0262006c04581b28037056c02081950016008c10d8275105e42a4030865503ee006a030c275105e16ac13680aa8083002c098802302b6052c93a802903660104035821b02aa02bc00a80e501ae025c31c8123073a20bc0f7929503a5002e04c9275036609ac905802302b6087c0058179090e080c4168fcb00c214bc125406184d612ec095920b0ac21d6c03584df0191002e04c9275036600a4135815b00c2209c7d8949b04be52c4885806b015e00540a483250252002c06b4061843e052c987806101ae04a4041806a81330654135949b25be03340d980171056208c04c40b989b2008a055c4d902f102a6089817880933f640ca4023809200140ca8023014b06cc07280a19c26060204cc90d0301013e0c1815e8047482c09880490366001401140498092013c049c15b011705dc049404f809e035c024807b23ba039431c809900d6048c413808b0a6a060204cc04923ba039403d804f01ae00140ca801702a20fdc1fe816901323fe40bc40998a6e323441388690301013e024804f01274774072404f82ee013c0ad408ba92205a2027c14b00f602aa024d2df0261008e0798194803709bc009d1c901c900160b8800524162b4c93a800902b60a240028299000a52c40a4825f02e2482c56992750366039410f800902b60184416884d104e3ec4417888507a60ad4885818b0b5e0c94065824f06d20d940bc8749056e15e408480d7014a002e04080fc800b004c00d92750012001407d8146800b006c009819f02e249d40048023000a042c009800b02e2067c00d8023000a04ec0f481548017004c005811b0092209c97840498036004c0b8819f004600140dd8fb10026046c8a281008017006c009819f02e2008c002814b02a9001608d927500122b4c0728ca902b604c40b486390276125403080d7104e317c002800a8047153400d806b0026046c0cf817124ea0024014858103b62b4c0728ca902b606340c38131073a0f4c027820700c208dc11c823b0eaa20bc413882d19d642a47dc884d02920ad40c590ad0612111c0e688e10302) (ReplayFast.packedGroup 6 0x196012820080c700942c94007804a001a030c02500fd011e012804680bb009406f405b804a06ca02ac0250361014601281ae809b00940d6404b804a1aba024c025020d00fe01280f880770094048402f804a0142016c20b004b00b4166802d004a075c0814025a3ba00940168015005e00f493a8011007611a40228102807b08140d08537017d00ee0f38102805f00b4017810303ce01340a5402f82ae00b601692df04f500b6012802f005a4b7c069402da3ba4b7c0179275002207c403292750022047400b802f00ba209c7d881d704ca2d24016925304f204041928114805b015401781f1005a53b40eb8249072900b693a8011023a005c02e882d1f9655dc2998827115e3ec413c8901005a053408093a70d4100be017867f007601840bb8689050100ee33f817700b500be96f800b23ba049c2f3803f04f50096017921f00d600ec93a8011002e00949058b7f001601cc094805d105a213401e814902da12bc0dc828f038900f6012920b16fe00bc0059275266a45c4763806c804b00f40ac8024807b00bc763891d001649d40678060805f3c9401785410902092c012c249243e01ac93a801104f6009400b91dd050203c4117402f805e108413280d8805f487c01d802f0b5e05fc2f2816d00ee4b7c78c402fa43e01ac01d92750022018c01e802f0092068a017c03b243e00bc031878f243e01ac93a8011007600f41eb824703f6005c1108211105e20b4442884d04ce0644192814900ee178411f402fa43e00ec3c7806b03f649d4008804b005e06d40dc81a900ea0f5c3ab852f157a2b6c84383af061e032c044915c809700ec2d7817f0932012a017c03b00f600bc2f0407b8076487c035824715e100f60fd803d01b9009601d8025021901d600b812f203e0e3c0dc4025804a010a02ac055035100fe05a8280807700ec2ec803f00f6056409b8f94807f00ec2ec803f010e002a01fc03f24ea0044257812680e749d4008826504a606d201fc03b0bb215041328b490d56121401f928b0ef608f41d69447043212ec26a85eb0236417c005406d80e606a202dc14f050100ee02d803b23ba06a201dc03b00da01ce0059275019d01b603d81590806177c09981c080b700ec48e805a80cb12bc005405b8016013693a81428077016c02692df0075018e0d4813f036901361328b4900f6056420185df1c3649840e190af04a20a841518073039211ac21c8517086900ee01d805b009a018c93a8011002e09e413d8061050214c42da812b203e0274035406384f6053c030c111004a015a01dc4990a8e0a142e985e50f4a55f493a8011002a09ec2a3849921b609945a4803a80b709945a4927500221aa4355805b002a12642a382850ba6179486d87a504f600ee140801702ee0154950808d105600842298823007607bc8cd918280b7487c35586a900d63c9414081fb24ea00440318017042220b47e58055219a4e9c0ef405581ba05dc088404d808a009407181d6809705b4039825500c10126096803d802e0352017c16d093246b2014c0ef2399009e0db942e803f097c855805b00e600bc97793c0802300f400f80110052001c0ca8005004e07cc0f58fa8807b012c008402b8ea6083c1614029803e072c0088249005201b403d801f007a02cc0328481005603dc08b402b8092065c29b804d005601ec43488f518420464035404d800a3fdc013404b800a176c0134049802a00a200fc029002201242ee84850ef6511c07f806b03e607ac08181850456007c0ca810f04364cd47dd4049a41607cc0f580150056040c0c2817c8053001401340158052012c2a692310022013400a94b300aa012478c93ac80ab001c072815f026206cc10f87530c722cd2014c04b0a9a0134a599231002201243ca8015093200a42a2873f24060154033c017011a014404181c70c72432202ac067008e2d5c0f84029809a012411285d5002a3c6401481650f6a0f1410b847101ce1a42025c0490e22126402580550a764b8439f84810a7612649708029002a089426a8e35042610e409c913680ab01349188011022252cc0d78b5700ad012e0258055296606ba02ac075009a48c429d85d1214213a4a5981b100a206cc0038055011501d601483fd0489012e9188265009600440ca81db000d012e00a804d00923c6403a804a8117121410e8c8280eb174429d801704ca01243ca8015009a076c003815f030204c407284930c72087c87990b7105e1d243aa890700d6030444f404b84ca2d4c0bc4049802a52cc06f81650baa169c8f18b812a4a52cc11280290092151423e80e7009606ca024c04d02ca17542d391e30a8a11f45c0952529660894014804901ce04c4025c075000d01260248acb0baa478c2a281650b4e08945c0802901ce52cc00a804b0baa478c0b28b81005211f4a92807586be22aa025c00702f2057c0728753040d012656585d523c615140b285a7044a2e0401480e70bca5494a59849900020a4c003822302f100a600a804d02ca0b9c36a8c470f6a2b2c0d385d503fe478c5c0847d011500560148049002a2d245778150802b012400a80750a0200a40b285d72a4a48c424c90bf00f6001c04b40498132005403a8501096205942eb9525009a126427b8c1300921da436d83a9013e2e4c04a804b0c2d027e1f88401033245e2024c04d00ea0054258809909fe))) (q (ReplayFast.packedGroup 5 0x840349190804300240088f97037d006e10d84e700d5000600c85df01d206f497e801302b20004035821b0679006600480110026014402d84592742227487f932d1e164bcc10c812f0076048403540138026003400c800503ee006c34481c7043e019c021839d00b201aa00dc019000a00340fb81e3008a0604003839d21ea01aa00cc00d06fa00340f18019000e07b40c04019801209da009c02f001b006400980050066018400d800d2416447c003800b20ee04f480e80ba801b006c00c8013000a00840058007089a008c006827526b601ac10c87871f222084acc400d80460064010800b000e00340098005089a006c2a68017105e209c41588851f72208c7f286330632463c14181ef019612ec2f586ed04d252f492481d300d6564c0fe82b707a6086c480836d054e4bd49cd872f0bc60e9a011c0550032004c002802100161134003803300c2005c22f8065103e50bc57181ef11424f8cad082691052086411840218036006400980050066018483b868927c6012c010806515e900865ab8e1303e1006e00c8013000a005c00d802123ca2d5c08840218032004c002801700a2009c02a401b8032004c00280170042126c9058d63000e017c005882f104e20ac41685ab1f62208c7e5801b16920144026804702561374229802b0072018c0658023009237343d485d300763134042808102f5008e9d3806d21da01aa00dc019002600146b191cc8033002400880190046016c014801b16ae00b2014c05b0012384c0084023814e2d8c011804701de01ca011c05316c600240088017002a008c3de8003014e01ac79280010442084401f882f104e20b43ad85ab1f723f2c85e806f08ca111c9cd86050175008e00c80530012004400a804f00463c94053800100ba01f400a890100d6014c0048011004200a40288049008e058402a4029801200a4008402380b6008c0b4404f96c6013a039c00900224734023403f80a6002400891cd00a100b69058b630261006600480110842001c00c803f01d210840038015241624040048011089a006401085df00e6117c29685250e4613a4063802d087e228444a808f085101ce0038015241624040048011089a006401084bb084e224c7dc8c25000e0024008920b230a0192029c14100a602e4003807309b23bca039c009002210840038019007f482c0048011002a017401a8063067e0432011c0070036008c0bc815f21e612ec126401b800e0392009c0130022090c01f4013802601cc0088019000e482c00d81de80e7042c003402d83c200b2033d0f31fae4e72012c02500cd006e012801a809f0094027406d804a066a001c0250005) (q (ReplayFast.packedGroup 3 0x20ac1e98061046e208c0358071003a00c401b84dd031208ca001c0010012004c006802f00ae0df40e3807900820014690853101a200cc001806b00c2126c00f40098002001c00681810032004c00a8f25007a00240088001001a00bc02b81c7014607dc10f90f3024a209c7d8801b001e0074863809b018a01aa00dc25f093620c49008149020900660048011002a0004009800d00061ef4012805680030004009800d16c6002c02b837d000a00cc067400196c600240088001001a00bc8c89513046e024a000c009002a003400c800100ba00d402140198976003408d8181266a3c2a000c4bb0032000400d85df01d2) (ReplayFast.packedGroup 1 0x80070012002c009800d008a000c24c802f03c6015c1be81c7043e04ac00292a310ae00cc00b8fd903ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40648 : (runProg 6 (evenMask 217) (s40648,get4 s40648 0) p40648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s40648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3312,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R Z4408 u56 56),Z1021,Z1021⟩,⟨Z1651,(R Z5848 u56 56),Z1651,Z1651⟩,⟨(R u82 Z2587 82),Z6877,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z406,Z3596,Z406,Z406⟩,⟨Z1235,(R Z4659 u56 56),Z1235,Z1235⟩,⟨(R u101 Z1936 101),Z6304,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2824,Z7442,Z2824,Z2824⟩⟩,⟨⟨(R Z642 u5 5),Z3818,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),Z4910,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),Z6532,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2980 121),(R Z7689 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z787,(R Z4108 u56 56),Z787,Z787⟩,⟨Z1537,(R Z5412 u56 56),Z1537,Z1537⟩,⟨Z2382,Z6681,Z2382,Z2382⟩,⟨Z3201,(R Z7807 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u6 Z1115 6),Z4472,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1712,Z5971,Z1712,Z1712⟩,⟨(R u52 Z2655 52),(R Z7335 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3644,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1251,(R Z4720 u56 56),Z1251,Z1251⟩,⟨(R (R Z2033 u8 8) u38 38),Z6340,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2857,(R Z7463 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z675,Z3864,Z675,Z675⟩,⟨(R u91 Z1430 91),Z5083,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2269 108),Z6562,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),(R Z7711 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z811,(R Z4175 u56 56),Z811,Z811⟩,⟨(R u27 Z1554 27),Z5545,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2428,Z6781,Z2428,Z2428⟩,Z3234⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3456,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1173 u7 7),Z4536,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1788,(R Z5998 u104 104),Z1788,Z1788⟩,⟨(R Z2722 u21 21),Z7361,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z554 91),Z3708,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4789 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2138 u44 44),Z6472,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2929 57),Z7637,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z710 74),(R Z3976 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1500,(R Z5153 u56 56),Z1500,Z1500⟩,⟨(R u101 Z2311 101),(R Z6596 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),(R Z7742 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z827,Z4244,Z827,Z827⟩,⟨(R u91 Z1592 91),Z5712,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z6828,Z2451,Z2451⟩,Z3267⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3564,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u71 Z1193 71),Z4596,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1878 37),Z6254,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7395,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3760,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1380 91),(R Z4862 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2160,(R Z6501 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R Z7659 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,(R (R Z4036 u8 8) u56 56),Z757,Z757⟩,⟨Z1519,(R Z5189 u56 56),Z1519,Z1519⟩,⟨(R Z2354 u38 38),(R Z6624 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,(R (R Z7773 u99 99) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z967 91),Z4324,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1629,(R Z5779 u56 56),Z1629,Z1629⟩,⟨(R Z2485 u104 104),(R (R Z6848 u99 99) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3316,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1032,Z4424,Z1032,Z1032⟩,⟨Z1655,(R Z5863 u56 56),Z1655,Z1655⟩,⟨(R u52 Z2597 52),Z7295,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3614,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1239,Z4672,Z1239,Z1239⟩,⟨Z1958,Z6312,Z1958,Z1958⟩,⟨(R Z2831 u56 56),Z7447,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z647,Z3830,Z647,Z647⟩,⟨(R u27 Z1402 27),Z5005,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2257 108),(R Z6537 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7695,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4124,Z796,Z796⟩,⟨Z1541,Z5443,Z1541,Z1541⟩,⟨Z2389,Z6704,Z2389,Z2389⟩,⟨Z3205,(R Z7815 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4488,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1735 u38 38),Z5985,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2662 52),Z7343,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3661,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4752 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),Z6452,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2894,Z7474,Z2894,Z2894⟩⟩,⟨⟨(R u6 Z685 6),Z3874,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1470,(R Z5098 u56 56),Z1470,Z1470⟩,⟨(R u108 Z2273 108),(R (R Z6569 u99 99) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),Z7722,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z815,Z4188,Z815,Z815⟩,⟨(R u27 Z1564 27),(R Z5568 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,(R Z6785 u104 104),Z2432,Z2432⟩,Z3245⟩⟩,⟨⟨⟨Z184,Z3469,Z184,Z184⟩,⟨(R u85 (R u71 Z1177 71) 85),Z4552,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7367 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,⟨(R u74 Z1352 74),(R Z4826 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2144 108),Z6484,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2933 121),(R Z7643 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R Z3992 u8 8),Z724,Z724⟩,⟨Z1504,Z5165,Z1504,Z1504⟩,⟨(R u101 Z2320 101),(R Z6606 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7747 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u82 Z922 82),Z4272,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R Z2460 u44 44),Z6833,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3274⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3570,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1203,Z4612,Z1203,Z1203⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6261 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2791,(R Z7426 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3783,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1384 91),(R Z4867 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,Z6509,Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R Z7665 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u71 Z761 71),Z4052,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1524,(R Z5303 u56 56),Z1524,Z1524⟩,⟨Z2368,(R Z6628 u104 104),Z2368,Z2368⟩,⟨Z3186,(R Z7784 u99 99),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z980 91),Z4348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,(R Z5785 u56 56),Z1634,Z1634⟩,⟨(R Z2537 u81 81),(R Z6854 u99 99),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4440,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1659,(R Z5871 u56 56),Z1659,Z1659⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z7299 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1243,Z4688,Z1243,Z1243⟩,⟨(R u37 Z1969 37),(R Z6317 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2840,Z7452,Z2840,Z2840⟩⟩,⟨⟨(R Z665 u69 69),Z3840,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5052 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),Z6545,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7700 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4144,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,(R Z5469 u56 56),Z1545,Z1545⟩,⟨Z2403,Z6769,Z2403,Z2403⟩,⟨Z3209,Z7836,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1134 82),Z4504,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1759,Z5990,Z1759,Z1759⟩,⟨(R (R u52 Z2670 52) u56 56),Z7350,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3670,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4757 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),(R Z6458 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2909 u104 104),Z7480,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z694 u10 10),Z3880,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1477,(R Z5111 u56 56),Z1477,Z1477⟩,⟨(R u37 Z2278 37),(R Z6580 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z7731,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z819,Z4212,Z819,Z819⟩,⟨(R u27 Z1571 27),Z5606,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,Z6791,Z2437,Z2437⟩,Z3257⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3475,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u71 Z1182 71),Z4568,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7372 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3743,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),(R Z4838 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u74 Z2150 74),Z6489,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2939 121),Z7649,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,(R Z4008 u8 8),Z747,Z747⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨Z2339,(R Z6612 u104 104),Z2339,Z2339⟩,⟨Z3169,Z7758,Z3169,Z3169⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4288,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1617,(R Z5757 u56 56),Z1617,Z1617⟩,⟨Z2465,Z6838,Z2465,Z2465⟩,Z3283⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3577,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4628,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1892 101),Z6270,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7432,Z2797,Z2797⟩⟩,⟨⟨Z608,Z3805,Z608,Z608⟩,⟨(R u91 Z1389 91),(R Z4887 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),Z6514,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),Z7676,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4072,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1528,Z5376,Z1528,Z1528⟩,⟨Z2374,Z6664,Z2374,Z2374⟩,⟨Z3193,(R Z7789 u99 99),Z3193,Z3193⟩⟩,⟨⟨Z995,Z4364,Z995,Z995⟩,⟨Z1642,(R Z5813 u56 56),Z1642,Z1642⟩,⟨(R u52 Z2555 52),(R Z6860 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3340,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z4456 u56 56),Z1095,Z1095⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5966,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2646 u99 99),Z7306,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u74 Z497 74),Z3637,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1247,Z4704,Z1247,Z1247⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6328,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2853,(R Z7458 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R Z670 u69 69),Z3859,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5069 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),Z6552,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u52 Z3063 52),(R Z7706 u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z807,Z4160,Z807,Z807⟩,⟨Z1550,(R Z5503 u56 56),Z1550,Z1550⟩,⟨Z2415,Z6774,Z2415,Z2415⟩,Z3219⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3437,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1155,Z4520,Z1155,Z1155⟩,⟨(R Z1763 u66 66),(R Z5994 u99 99),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u37 Z2703 37),(R Z7354 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3692,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u10 10),(R (R Z4764 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2112,(R Z6462 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2917 57),Z7487,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z703 74),Z3885,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1487 85),(R Z5144 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2296 37),(R Z6592 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),(R Z7736 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z823,Z4228,Z823,Z823⟩,⟨(R u91 Z1585 91),(R Z5659 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,(R Z6821 u104 104),Z2444,Z2444⟩,Z3262⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3540,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1187 85),Z4584,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u52 Z1834 52),Z6236,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2771,Z7383,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z592 74),Z3750,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1372 27),(R Z4856 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6496,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2943 121),(R Z7654 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4024 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1514,(R Z5183 u56 56),Z1514,Z1514⟩,⟨Z2348,(R Z6620 u104 104),Z2348,Z2348⟩,⟨Z3175,Z7767,Z3175,Z3175⟩⟩,⟨⟨Z936,Z4304,Z936,Z936⟩,⟨Z1624,Z5774,Z1624,Z1624⟩,⟨(R u108 Z2473 108),Z6843,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3291⟩⟩,⟨⟨⟨(R u71 Z385 71),Z3591,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1231,Z4644,Z1231,Z1231⟩,⟨(R u101 Z1898 101),Z6288,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,(R Z7436 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨(R u91 Z1393 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2222 u99 99),Z6524,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2976 121),Z7685,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,Z4092,Z780,Z780⟩,⟨Z1532,Z5381,Z1532,Z1532⟩,⟨Z2378,Z6670,Z2378,Z2378⟩,⟨Z3197,(R Z7796 u99 99),Z3197,Z3197⟩⟩,⟨⟨(R u52 Z1009 52),Z4388,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1647,(R Z5834 u56 56),Z1647,Z1647⟩,⟨(R u82 Z2577 82),Z6871,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3313,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1026 82),Z4412,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1652,(R Z5849 u56 56),Z1652,Z1652⟩,⟨(R Z2588 u116 116),Z6881,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3602,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1236,(R Z4660 u56 56),Z1236,Z1236⟩,⟨(R u101 Z1937 101),Z6305,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2827 u56 56),Z7443,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3820,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),Z4914,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),(R Z6533 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2981 121),Z7691,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z789,Z4112,Z789,Z789⟩,⟨Z1538,Z5431,Z1538,Z1538⟩,⟨Z2383,Z6684,Z2383,Z2383⟩,⟨Z3202,(R Z7809 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4476,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1726,Z5972,Z1726,Z1726⟩,⟨(R u52 Z2656 52),Z7337,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3645,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1252,Z4724,Z1252,Z1252⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6348,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2858,(R Z7465 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u6 Z679 6),Z3866,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1446,(R Z5084 u56 56),Z1446,Z1446⟩,⟨(R u108 Z2270 108),Z6564,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3097 108),Z7718,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z812,(R Z4176 u56 56),Z812,Z812⟩,⟨(R u27 Z1558 27),Z5546,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6782,Z2429,Z2429⟩,Z3239⟩⟩,⟨⟨⟨Z172,Z3462,Z172,Z172⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4540 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z1789,(R Z5999 u104 104),Z1789,Z1789⟩,⟨(R u101 Z2729 101),(R (R Z7362 u99 99) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3713,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1348 82),(R (R Z4795 u8 8) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6473,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2930 121),Z7638,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z713,(R Z3980 u8 8),Z713,Z713⟩,⟨Z1501,Z5154,Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R Z6598 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),(R Z7743 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z828,Z4248,Z828,Z828⟩,⟨(R u91 Z1596 91),(R Z5713 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,Z6829,Z2455,Z2455⟩,Z3268⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3566,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u71 Z1194 71),Z4600,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1879 37),Z6256,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z7423,Z2781,Z2781⟩⟩,⟨⟨(R u108 Z600 108),Z3762,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),(R Z4863 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2161 74),(R Z6502 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2949 57),(R Z7661 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4040 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1520,Z5217,Z1520,Z1520⟩,⟨(R Z2355 u38 38),(R Z6625 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3182,(R (R Z7774 u99 99) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u91 Z970 91),Z4328,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1630,Z5780,Z1630,Z1630⟩,⟨(R u57 Z2490 57),(R Z6850 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1040 u116 116),Z4428,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1656,(R Z5865 u56 56),Z1656,Z1656⟩,⟨(R u52 Z2600 52),Z7296,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3615,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1240,Z4676,Z1240,Z1240⟩,⟨(R u37 Z1959 37),(R Z6313 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2834,Z7448,Z2834,Z2834⟩⟩,⟨⟨Z650,Z3833,Z650,Z650⟩,⟨(R u27 Z1403 27),Z5020,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2258 108),(R Z6538 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7696,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4128,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1542,Z5452,Z1542,Z1542⟩,⟨Z2392,Z6764,Z2392,Z2392⟩,⟨Z3206,(R Z7816 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4492,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1737 u38 38),Z5986,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2663 52),(R Z7344 u99 99),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z512,Z3663,Z512,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4753 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2070 57),Z6454,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2900,Z7476,Z2900,Z2900⟩⟩,⟨⟨(R u6 Z686 6),Z3875,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1473 u21 21),Z5100,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2274 108),(R (R Z6570 u99 99) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3110 57),Z7724,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z816,Z4192,Z816,Z816⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,Z6787,Z2433,Z2433⟩,Z3246⟩⟩,⟨⟨⟨Z185,Z3470,Z185,Z185⟩,⟨(R u85 Z1178 85),Z4556,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u52 Z1821 52),Z6020,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2738 101),(R Z7368 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z3722,Z565,Z565⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4827 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 Z2145 108),Z6485,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),(R Z7644 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z727,(R Z3996 u8 8),Z727,Z727⟩,⟨Z1505,(R Z5168 u56 56),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R Z6607 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3160,Z7754,Z3160,Z3160⟩⟩,⟨⟨(R u82 Z924 82),Z4276,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1608,(R Z5747 u56 56),Z1608,Z1608⟩,⟨(R Z2461 u44 44),Z6834,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3276⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3572,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1206,Z4616,Z1206,Z1206⟩,⟨(R u101 Z1889 101),(R Z6262 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,Z7428,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z605 74),Z3793,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1385 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,Z6510,Z2181,Z2181⟩,⟨(R u57 Z2953 57),(R Z7666 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4056,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1525,(R Z5308 u56 56),Z1525,Z1525⟩,⟨Z2370,Z6654,Z2370,Z2370⟩,⟨Z3187,(R Z7785 u99 99),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z982 91),Z4352,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,Z5788,Z1635,Z1635⟩,⟨Z2541,(R Z6855 u99 99),Z2541,Z2541⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4444,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5890,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2642 u116 116),Z7301,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3632,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1244,Z4692,Z1244,Z1244⟩,⟨(R u37 Z1970 37),(R Z6318 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,(R (R Z7453 u99 99) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z666 u69 69),Z3841,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5053 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),Z6546,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7702 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4148,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1546,(R Z5490 u56 56),Z1546,Z1546⟩,⟨Z2404,(R Z6770 u99 99),Z2404,Z2404⟩,⟨Z3210,Z7840,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z1136,Z4508,Z1136,Z1136⟩,⟨(R Z1760 u66 66),Z5991,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7351,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3689,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4758 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6459 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7481,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z698 74),Z3881,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1481 85),Z5128,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2285 37),(R Z6582 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),Z7732,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z820,Z4216,Z820,Z820⟩,⟨(R u27 Z1572 27),Z5616,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,Z6818,Z2438,Z2438⟩,Z3258⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3512,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1183,Z4572,Z1183,Z1183⟩,⟨(R u52 Z1828 52),Z6028,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7374 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3746,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1367 27),(R Z4842 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u74 Z2152 74),Z6490,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2940 121),Z7650,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4012 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1511,Z5178,Z1511,Z1511⟩,⟨Z2341,(R Z6617 u104 104),Z2341,Z2341⟩,⟨Z3172,Z7760,Z3172,Z3172⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4292,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1620,Z5760,Z1620,Z1620⟩,⟨(R u108 Z2467 108),(R Z6839 u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3578,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4632,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1894 101),Z6282,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,Z7433,Z2800,Z2800⟩⟩,⟨⟨(R u108 Z609 108),Z3809,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1390 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z6515,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2973 121),Z7677,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4080,Z773,Z773⟩,⟨Z1529,Z5377,Z1529,Z1529⟩,⟨Z2375,Z6665,Z2375,Z2375⟩,⟨Z3194,(R Z7790 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R u52 Z999 52),Z4372,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1643,(R Z5819 u56 56),Z1643,Z1643⟩,⟨(R Z2566 u18 18),(R Z6861 u104 104),(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3341,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1109 6),Z4460,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5968,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),Z7332,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u74 Z498 74),Z3639,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1248,Z4708,Z1248,Z1248⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6329,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2854,(R Z7459 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨(R u91 Z1427 91),Z5072,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2266 108),Z6558,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u52 Z3070 52),(R Z7707 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z808,Z4164,Z808,Z808⟩,⟨Z1551,(R Z5504 u56 56),Z1551,Z1551⟩,⟨Z2418,Z6776,Z2418,Z2418⟩,Z3220⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3439,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1157,Z4524,Z1157,Z1157⟩,⟨Z1773,(R Z5995 u99 99),Z1773,Z1773⟩,⟨(R u37 Z2708 37),Z7356,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3694,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4765 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2117,(R Z6464 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2918 57),Z7633,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z704 74),Z3886,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1488 85),Z5148,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2304 101),(R Z6593 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R Z7738 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z824,Z4232,Z824,Z824⟩,⟨(R u91 Z1586 91),Z5661,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,Z6823,Z2445,Z2445⟩,Z3263⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3546,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4587,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u52 Z1837 52),Z6245,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7385,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z593 74),Z3752,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1377 27),(R Z4857 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),(R Z6497 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2945 121),(R Z7655 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,(R Z4028 u8 8),Z753,Z753⟩,⟨Z1515,Z5184,Z1515,Z1515⟩,⟨(R Z2350 u38 38),(R Z6621 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3178,Z7768,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,(R Z5775 u56 56),Z1626,Z1626⟩,⟨(R u108 Z2474 108),Z6845,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3292⟩⟩,⟨⟨⟨(R u71 Z387 71),Z3593,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1232,Z4648,Z1232,Z1232⟩,⟨(R u101 Z1899 101),Z6289,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,Z7438,Z2804,Z2804⟩⟩,⟨⟨Z621,Z3814,Z621,Z621⟩,⟨(R u27 Z1395 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2250 108),Z6525,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2977 121),Z7686,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z781,Z4096,Z781,Z781⟩,⟨Z1533,(R Z5399 u56 56),Z1533,Z1533⟩,⟨Z2379,Z6672,Z2379,Z2379⟩,⟨Z3198,(R Z7803 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z1010 u18 18),Z4396,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1648,(R Z5839 u56 56),Z1648,Z1648⟩,⟨Z2584,Z6872,Z2584,Z2584⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3314,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1027 82),Z4416,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1653,(R Z5853 u56 56),Z1653,Z1653⟩,⟨Z2594,Z6882,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z424 1),Z3603,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1237,Z4664,Z1237,Z1237⟩,⟨(R u101 Z1939 101),Z6308,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),(R Z7444 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z644 u5 5),Z3823,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),Z4959,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2255 108),(R Z6534 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2982 121),Z7692,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,⟨Z1539,Z5432,Z1539,Z1539⟩,⟨Z2386,Z6688,Z2386,Z2386⟩,⟨Z3203,(R Z7810 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1123 85),Z4480,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1733 u38 38),Z5982,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2657 52),Z7340,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3649,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1253,Z4728,Z1253,Z1253⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6449,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2887,(R Z7466 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u6 Z680 6),Z3868,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z6566,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3100 u116 116),Z7720,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z813,Z4180,Z813,Z813⟩,⟨(R u27 Z1559 27),(R Z5547 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6783,Z2430,Z2430⟩,Z3240⟩⟩,⟨⟨⟨Z175,Z3463,Z175,Z175⟩,⟨(R u85 Z1175 85),Z4544,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1791,(R Z6000 u104 104),Z1791,Z1791⟩,⟨(R u101 Z2732 101),(R Z7364 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3716,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4806 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6474,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2931 121),Z7641,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z3984 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1502,Z5155,Z1502,Z1502⟩,⟨(R u101 Z2316 101),(R Z6600 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R Z7745 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z829,Z4252,Z829,Z829⟩,⟨(R u91 Z1597 91),Z5716,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2456 u44 44),(R Z6830 u99 99),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3270⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1201,Z4604,Z1201,Z1201⟩,⟨(R u37 Z1880 37),(R Z6258 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,Z7424,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z602 74),Z3763,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1382 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u74 Z2162 74),(R Z6503 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2950 57),(R Z7662 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4044 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1521,Z5276,Z1521,Z1521⟩,⟨Z2365,(R Z6626 u104 104),Z2365,Z2365⟩,⟨Z3183,(R (R Z7775 u99 99) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u91 Z971 91),Z4332,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1631,Z5782,Z1631,Z1631⟩,⟨(R u57 Z2493 57),(R Z6851 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1070 85),Z4432,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1657,(R Z5869 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2601 52),Z7297,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3616,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,(R Z4680 u56 56),Z1241,Z1241⟩,⟨(R u37 Z1960 37),(R Z6314 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2837,Z7450,Z2837,Z2837⟩⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,⟨(R u27 Z1404 27),(R Z5038 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),(R Z6539 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7697 u99 99) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4132,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,(R Z5460 u56 56),Z1543,Z1543⟩,⟨Z2394,Z6767,Z2394,Z2394⟩,⟨Z3207,(R Z7817 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),Z4496,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1750,Z5988,Z1750,Z1750⟩,⟨(R u52 Z2667 52),(R Z7345 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3665,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4755 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2074 57),Z6456,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7477,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z687,Z3876,Z687,Z687⟩,⟨(R u85 Z1475 85),Z5105,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2275 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3111 57),Z7725,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z817,Z4200,Z817,Z817⟩,⟨(R u27 Z1566 27),Z5596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,Z6788,Z2434,Z2434⟩,Z3247⟩⟩,⟨⟨⟨Z186,Z3472,Z186,Z186⟩,⟨(R u71 Z1180 71),Z4560,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R u101 Z2740 101),(R Z7369 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z570,Z3724,Z570,Z570⟩,⟨(R u27 Z1362 27),(R Z4831 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6486,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2935 121),Z7646,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R Z4000 u8 8),Z728,Z728⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨Z2329,(R Z6608 u104 104),Z2329,Z2329⟩,⟨Z3161,Z7756,Z3161,Z3161⟩⟩,⟨⟨(R u82 Z927 82),Z4280,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1614,(R Z5748 u56 56),Z1614,Z1614⟩,⟨(R u108 Z2462 108),Z6836,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3277⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3574,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1212,Z4620,Z1212,Z1212⟩,⟨(R u101 Z1890 101),(R Z6264 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,Z7429,Z2794,Z2794⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3795,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1387 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z7673,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4060,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1526,(R Z5309 u56 56),Z1526,Z1526⟩,⟨Z2371,Z6656,Z2371,Z2371⟩,⟨Z3188,(R Z7786 u99 99),Z3188,Z3188⟩⟩,⟨⟨(R Z985 u81 81),(R Z4356 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1640,(R Z5798 u56 56),Z1640,Z1640⟩,⟨(R u52 Z2544 52),(R Z6857 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3337,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4448,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5910,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2644 u99 99) u116 116),Z7304,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3633,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1245,(R Z4696 u56 56),Z1245,Z1245⟩,⟨(R u37 Z1972 37),(R Z6320 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2842,(R Z7455 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R Z668 u69 69),Z3854,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z6548,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7703 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z805,Z4152,Z805,Z805⟩,⟨Z1547,Z5492,Z1547,Z1547⟩,⟨Z2406,(R Z6771 u104 104),Z2406,Z2406⟩,Z3211⟩⟩,⟨⟨⟨Z161,Z3433,Z161,Z161⟩,⟨(R u82 Z1139 82),Z4512,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1761 u66 66),Z5992,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7352,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u27 Z532 27),Z3690,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4761 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6460 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7482,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z700,Z3882,Z700,Z700⟩,⟨(R u85 Z1482 85),(R Z5134 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2290 37),(R Z6584 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3123 57),(R (R Z7733 u99 99) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z821,Z4220,Z821,Z821⟩,⟨(R u91 Z1580 91),(R Z5634 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,Z6819,Z2439,Z2439⟩,Z3259⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3538,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u71 Z1184 71),(R Z4576 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u52 Z1830 52),Z6233,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2753,(R Z7375 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z590 u44 44),Z3747,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1368 27),(R Z4852 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2154 108),Z6492,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2941 121),Z7651,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4016 u8 8),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1512,(R Z5179 u56 56),Z1512,Z1512⟩,⟨Z2342,(R Z6618 u104 104),Z2342,Z2342⟩,⟨Z3173,Z7761,Z3173,Z3173⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4296,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1621,Z5767,Z1621,Z1621⟩,⟨(R u108 Z2468 108),(R Z6840 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3579,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1229,(R Z4636 u56 56),Z1229,Z1229⟩,⟨(R u101 Z1895 101),Z6285,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,Z7434,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z610 108),Z3810,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1391 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2197 108),Z6516,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),Z7680,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,⟨Z1530,(R Z5378 u56 56),Z1530,Z1530⟩,⟨Z2376,Z6666,Z2376,Z2376⟩,⟨Z3195,(R Z7794 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u52 Z1007 52),Z4380,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1644,(R Z5828 u56 56),Z1644,Z1644⟩,⟨Z2573,(R Z6862 u104 104),Z2573,Z2573⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨Z88,Z3343,Z88,Z88⟩,⟨Z1110,Z4464,Z1110,Z1110⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5969,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2650 52),Z7333,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u74 Z501 74),Z3641,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1249,(R Z4712 u56 56),Z1249,Z1249⟩,⟨Z2016,Z6332,Z2016,Z2016⟩,⟨Z2855,(R Z7460 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u6 Z673 6),Z3861,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1428 91),Z5078,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),Z6560,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3075 u44 44),(R Z7709 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z809,Z4168,Z809,Z809⟩,⟨Z1552,(R Z5505 u56 56),Z1552,Z1552⟩,⟨Z2420,Z6777,Z2420,Z2420⟩,Z3232⟩⟩,⟨⟨⟨Z165,Z3441,Z165,Z165⟩,⟨(R (R Z1169 u7 7) u21 21),Z4528,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1786,(R Z5996 u99 99),Z1786,Z1786⟩,⟨(R u37 Z2712 37),Z7357,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3696,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1344 82),(R Z4766 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2122,Z6469,Z2122,Z2122⟩,⟨(R u57 Z2924 57),(R Z7634 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z707,Z3887,Z707,Z707⟩,⟨(R u85 Z1493 85),Z5151,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2307 101),(R Z6594 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R Z7739 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z825,Z4236,Z825,Z825⟩,⟨(R u91 Z1590 91),Z5671,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,Z6826,Z2449,Z2449⟩,Z3264⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3550,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 Z1189 85),Z4588,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z1859 108),Z6246,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7386,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3756,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1378 91),(R Z4858 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6498 u99 99),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z2946,(R Z7657 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z754,(R Z4032 u8 8),Z754,Z754⟩,⟨Z1516,(R Z5187 u56 56),Z1516,Z1516⟩,⟨(R Z2351 u38 38),(R Z6622 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3179,(R (R Z7770 u99 99) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1627,Z5776,Z1627,Z1627⟩,⟨Z2477,Z6846,Z2477,Z2477⟩,Z3293⟩⟩,⟨⟨⟨Z396,Z3594,Z396,Z396⟩,⟨Z1233,Z4652,Z1233,Z1233⟩,⟨(R u101 Z1901 101),Z6301,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,Z7439,Z2805,Z2805⟩⟩,⟨⟨(R Z639 u5 5),Z3816,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1396 27),(R Z4903 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),Z6528,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2978 121),Z7687,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z783,Z4100,Z783,Z783⟩,⟨Z1534,(R Z5404 u56 56),Z1534,Z1534⟩,⟨Z2380,Z6678,Z2380,Z2380⟩,⟨Z3199,(R Z7805 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u82 Z1016 82),Z4400,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1649,(R Z5843 u56 56),Z1649,Z1649⟩,⟨(R u82 Z2585 82),Z6873,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3315,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1029 82),Z4420,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1654,(R Z5857 u56 56),Z1654,Z1654⟩,⟨(R u52 Z2595 52),Z6883,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3613,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,Z4668,Z1238,Z1238⟩,⟨(R (R Z1957 u70 70) u104 104),Z6310,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R Z2830 u56 56),(R Z7445 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z645,Z3824,Z645,Z645⟩,⟨(R u27 Z1401 27),Z4964,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),(R Z6536 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7694,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z793,Z4120,Z793,Z793⟩,⟨Z1540,Z5441,Z1540,Z1540⟩,⟨Z2388,Z6702,Z2388,Z2388⟩,⟨Z3204,(R Z7811 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3372,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u85 Z1125 85),Z4484,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1734 u38 38),Z5984,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2661 52),Z7342,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3651,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6450,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R Z7467 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z681,Z3873,Z681,Z681⟩,⟨(R Z1469 u21 21),Z5092,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2272 108),Z6568,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,Z7721,Z3105,Z3105⟩⟩,⟨⟨Z814,Z4184,Z814,Z814⟩,⟨(R u27 Z1560 27),Z5550,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,(R Z6784 u99 99),Z2431,Z2431⟩,Z3241⟩⟩,⟨⟨⟨Z176,Z3465,Z176,Z176⟩,⟨(R u85 Z1176 85),Z4548,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u101 Z2734 101),(R Z7365 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3718,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 Z1351 82),(R (R Z4809 u8 8) u56 56),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6482,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2932 121),Z7642,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z721 u70 70),(R Z3988 u8 8),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1503,Z5156,Z1503,Z1503⟩,⟨(R u101 Z2317 101),(R Z6605 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R Z7746 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u82 Z920 82),Z4256,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1598 91),(R Z5734 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2458 u44 44),(R Z6831 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3271⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3569,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,(R Z4608 u56 56),Z1202,Z1202⟩,⟨(R u37 Z1885 37),(R Z6260 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,(R Z7425 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z603 74),Z3764,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1383 91),(R Z4865 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u74 Z2163 74),(R Z6504 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2951 57),(R Z7664 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z760,(R Z4048 u8 8),Z760,Z760⟩,⟨Z1523,(R Z5294 u56 56),Z1523,Z1523⟩,⟨Z2367,(R Z6627 u104 104),Z2367,Z2367⟩,⟨Z3184,(R Z7782 u99 99),Z3184,Z3184⟩⟩,⟨⟨(R u91 Z979 91),Z4344,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1632,(R Z5783 u56 56),Z1632,Z1632⟩,⟨(R u121 Z2516 121),(R Z6853 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4436,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1658,(R Z5870 u56 56),Z1658,Z1658⟩,⟨(R u52 Z2604 52),(R Z7298 u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3619,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1242,Z4684,Z1242,Z1242⟩,⟨(R u37 Z1961 37),(R Z6316 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2839,Z7451,Z2839,Z2839⟩⟩,⟨⟨Z660,Z3837,Z660,Z660⟩,⟨(R u91 Z1421 91),(R Z5047 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),(R Z6540 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7699 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z800,Z4140,Z800,Z800⟩,⟨Z1544,Z5462,Z1544,Z1544⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,⟨Z3208,Z7835,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1132 82),(R Z4500 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1752,Z5989,Z1752,Z1752⟩,⟨(R (R u52 Z2668 52) u56 56),Z7347,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4756 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2076 57),(R Z6457 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7478,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u6 Z691 6),Z3879,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1476,Z5107,Z1476,Z1476⟩,⟨Z2276,(R Z6578 u99 99),Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7726,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z818,Z4204,Z818,Z818⟩,⟨(R u27 Z1570 27),(R Z5604 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,Z6790,Z2435,Z2435⟩,Z3251⟩⟩,⟨⟨⟨Z187,Z3473,Z187,Z187⟩,⟨Z1181,Z4564,Z1181,Z1181⟩,⟨(R u52 Z1824 52),Z6024,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7371 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3742,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2148,Z6488,Z2148,Z2148⟩,⟨(R u121 Z2936 121),Z7647,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z731,(R Z4004 u8 8),Z731,Z731⟩,⟨Z1509,(R Z5174 u56 56),Z1509,Z1509⟩,⟨Z2332,(R Z6610 u104 104),Z2332,Z2332⟩,⟨Z3166,Z7757,Z3166,Z3166⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4284,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1616,(R Z5749 u56 56),Z1616,Z1616⟩,⟨Z2464,Z6837,Z2464,Z2464⟩,Z3280⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3575,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4624,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1891 101),Z6269,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,Z7431,Z2795,Z2795⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3799,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1388 91),(R Z4886 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),Z6513,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2955 57),Z7675,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4068,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1527,(R Z5323 u56 56),Z1527,Z1527⟩,⟨Z2373,Z6662,Z2373,Z2373⟩,⟨Z3192,(R Z7788 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z989,Z4360,Z989,Z989⟩,⟨Z1641,(R Z5807 u56 56),Z1641,Z1641⟩,⟨(R u52 Z2553 52),(R Z6858 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4452,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5922 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7305,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3635,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1246,Z4700,Z1246,Z1246⟩,⟨(R u101 Z1998 101),Z6325,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,(R Z7456 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R Z669 u69 69),Z3858,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),Z6550,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3052,(R Z7704 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z806,Z4156,Z806,Z806⟩,⟨Z1548,(R Z5499 u56 56),Z1548,Z1548⟩,⟨Z2414,Z6773,Z2414,Z2414⟩,Z3214⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3434,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨(R Z1762 u66 66),(R Z5993 u99 99),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2700,(R Z7353 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3691,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R Z4762 u8 8),Z1307,Z1307⟩,⟨(R u121 Z2109 121),(R Z6461 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),Z7486,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z701,Z3883,Z701,Z701⟩,⟨Z1483,Z5141,Z1483,Z1483⟩,⟨(R u37 Z2291 37),(R Z6590 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R Z7735 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z822,Z4224,Z822,Z822⟩,⟨(R u91 Z1584 91),(R Z5649 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,(R Z6820 u99 99),Z2443,Z2443⟩,Z3260⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3539,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4580,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z1831,Z6234,Z1831,Z1831⟩,⟨Z2762,(R Z7376 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3749,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1369 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2155 108),Z6494,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),(R (R Z7652 u99 99) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z751,(R Z4020 u8 8),Z751,Z751⟩,⟨Z1513,Z5180,Z1513,Z1513⟩,⟨Z2345,(R Z6619 u104 104),Z2345,Z2345⟩,⟨Z3174,Z7766,Z3174,Z3174⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4300 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1622,Z5773,Z1622,Z1622⟩,⟨Z2471,Z6842,Z2471,Z2471⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3589,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1230,Z4640,Z1230,Z1230⟩,⟨(R u101 Z1896 101),Z6286,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R Z7435 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u108 Z611 108),Z3811,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2203 108),Z6522,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2975 121),Z7681,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z778,Z4088,Z778,Z778⟩,⟨Z1531,Z5379,Z1531,Z1531⟩,⟨Z2377,Z6668,Z2377,Z2377⟩,⟨Z3196,(R Z7795 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u52 Z1008 52),Z4384,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1646,Z5829,Z1646,Z1646⟩,⟨(R u82 Z2574 82),Z6869,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3351,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u6 Z1111 6),Z4468,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5970,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2651 52),(R Z7334 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u74 Z504 74),Z3642,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1250,(R Z4716 u56 56),Z1250,Z1250⟩,⟨(R (R Z2032 u38 38) u56 56),Z6338,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2856,(R Z7462 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z674,Z3863,Z674,Z674⟩,⟨(R u91 Z1429 91),Z5082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2268 108),Z6561,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),(R Z7710 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z810,Z4172,Z810,Z810⟩,⟨Z1553,Z5529,Z1553,Z1553⟩,⟨Z2427,Z6778,Z2427,Z2427⟩,Z3233⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3443,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1170 u21 21),Z4532,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1787,(R Z5997 u104 104),Z1787,Z1787⟩,⟨(R u37 Z2714 37),Z7359,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3707,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1345 74),(R (R Z4780 u8 8) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2134,Z6470,Z2134,Z2134⟩,⟨(R u57 Z2925 57),(R Z7635 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z709 74),Z3891,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1496,Z5152,Z1496,Z1496⟩,⟨(R u101 Z2310 101),(R Z6595 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),(R Z7740 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z826,(R Z4240 u56 56),Z826,Z826⟩,⟨(R u91 Z1591 91),(R Z5689 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,Z6827,Z2450,Z2450⟩,Z3265⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3563,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4592,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6249,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7387,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z596,Z3758,Z596,Z596⟩,⟨(R u91 Z1379 91),(R Z4861 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6500 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2947 57),(R Z7658 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4035 u8 8) u56 56),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1518,(R Z5188 u56 56),Z1518,Z1518⟩,⟨(R Z2353 u38 38),(R Z6623 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3180,(R (R Z7771 u99 99) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u27 Z954 27),Z4320,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,Z5778,Z1628,Z1628⟩,⟨(R u108 Z2480 108),Z6847,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3294⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3595,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1234,Z4656,Z1234,Z1234⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6302,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2806,Z7441,Z2806,Z2806⟩⟩,⟨⟨(R Z640 u5 5),Z3817,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),Z4906,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2252 108),Z6530,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2979 121),(R Z7688 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z784,Z4104,Z784,Z784⟩,⟨Z1536,(R Z5408 u56 56),Z1536,Z1536⟩,⟨Z2381,Z6680,Z2381,Z2381⟩,⟨Z3200,(R Z7806 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u82 Z1018 82),Z4404,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1650,(R Z5847 u56 56),Z1650,Z1650⟩,⟨(R u82 Z2586 82),Z6876,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40648 ok40648)
