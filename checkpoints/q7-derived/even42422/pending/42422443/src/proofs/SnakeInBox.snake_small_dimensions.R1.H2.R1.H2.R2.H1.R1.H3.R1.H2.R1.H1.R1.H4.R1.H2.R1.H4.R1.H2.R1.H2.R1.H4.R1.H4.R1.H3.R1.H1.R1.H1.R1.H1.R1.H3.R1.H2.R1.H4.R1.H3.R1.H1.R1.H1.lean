import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 136352864755832) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 9298023806540972556346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899561) (lf 129755660517446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (node (lf 12617883812) (lf 7895963151853741735960) (lf 12617883812) (lf 12617883812)) (node (lf 1744981) (lf 13153894451) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 8781587015776552484896) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 837755301926486044) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 7084324429206577840156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 1153030368271532102) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 8781713137456840015942) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357582479) (lf 1026915282369413164) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 7822284270745919422504) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731139018789) (lf 103364428267546) (lf 57731139018789) (lf 57731139018789)) (lf 8658083937))) (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 117660831187030) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912455614661) (lf 1117009269243183188) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 130856782774366) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480967) (lf 3391859) (lf 10671480967) (lf 10671480967)) (node (lf 130853629116558) (lf 7084333434206809341976) (lf 130853629116558) (lf 130853629116558)) (node (lf 6376054855) (lf 16577790056) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 8191237164420267802660) (lf 1859795) (lf 1859795))) (node (node (lf 101165808427144) (lf 1134992877333479452) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622825) (lf 810733701276532764) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 9127149576) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419804) (lf 9445777921807710224476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 1035935128356700206) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9150548923247225389096) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 120957017227296) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1117018061242564708) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 9127223304) (lf 745551) (lf 745551)) (node (lf 138554371768492) (lf 8781532962685419290638) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 221203) (lf 3441023) (lf 221203) (lf 221203)) (node (lf 417827) (lf 1117002668952191000) (lf 417827) (lf 417827)) (node (lf 6510272537) (lf 1112496871106445348) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 8117459212916736180292) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214830107) (lf 878296496611885096) (lf 2214830107) (lf 2214830107)) (node (lf 1548349) (lf 1144024266984898588) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 7674584199774221926408) (lf 53332690051105) (lf 53332690051105)) (lf 139104664527069)) (node (node (lf 10805829789) (lf 1144021519816441908) (lf 10805829789) (lf 10805829789)) (node (lf 8657575969) (lf 9297996777246626889772) (lf 8657575969) (lf 8657575969)) (node (lf 108203214782563847118798918) (lf 140748495257636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488291) (lf 6420169582758764707864) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302181903) (lf 1062947927477813256) (lf 5302181903) (lf 5302181903)) (node (lf 7449976937) (lf 8191345245313766752282) (lf 7449976937) (lf 7449976937))) (node (node (lf 10182981059645553180690) (lf 954870333587488792) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1098981675319574692) (lf 9371657643955939688476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 1112497972765573188) (lf 14967087323) (lf 14967087323)) (node (lf 8121131113) (lf 8707908145663846449220) (lf 8121131113) (lf 8121131113))) (node (node (lf 990895282853224602) (lf 1116985075893731368) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33538661785629) (lf 7895981169550786134046) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095471648) (lf 87970459942926) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304358887615)) (node (node (lf 15235063971) (lf 107215269396544) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 7047274597) (lf 127555966140476) (lf 7047274597) (lf 7047274597)) (lf 3293467)))) (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 963886881576763476) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504854511682) (lf 109964048465984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 122059750096976) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 110512261243017) (lf 3424613) (lf 110512261243017) (lf 110512261243017)) (node (lf 129754989961380) (lf 9150341748868272947224) (lf 129754989961380) (lf 129754989961380)) (node (lf 761941) (lf 16577511494) (lf 761941) (lf 761941)) (node (lf 2023669) (lf 8707863089876363362336) (lf 2023669) (lf 2023669))) (node (node (lf 270361) (lf 109961632899100) (lf 270361) (lf 270361)) (node (lf 4362543129) (lf 774704904257503260) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 1062963873282097232) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 8560289163674697580624) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 1135014320024813612) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 954873083440300072) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678076773038304280612) (lf 120956614574106) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889590881))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 136352864600160) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 140753058660456) (lf 1941613) (lf 1941613))) (node (node (lf 10805698697) (lf 3375481) (lf 10805698697) (lf 10805698697)) (node (lf 4362461229) (lf 7896044216647034552344) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631447) (lf 16577839214) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 8781641061171104284708) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 878297595452440606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638710399019) (lf 900822190524940316) (lf 34638710399019) (lf 34638710399019)) (node (lf 140202699612375) (lf 114358336749576) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768237)) (node (node (lf 35736342749209) (lf 837768496066019380) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 1134999473396383784) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 130852622024736) (lf 134706081079493) (lf 134706081079493)) (lf 141304291852480))) (node (node (node (lf 107763146489989) (lf 3195211) (lf 107763146489989) (lf 107763146489989)) (node (lf 128104447402149) (lf 1144039659006836836) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 806222407751811080) (lf 1794243) (lf 1794243)) (node (lf 7449927727) (lf 8707863079980758712334) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 963853889584152600) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 1062947929356861476) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 9445624786226239815748) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361947) (lf 878304193193394216) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 1116978477548699676) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 8560136001704948105224) (lf 70925010329681) (lf 70925010329681)) (lf 9445872513900345131228)) (node (node (lf 12953329823) (lf 954865384912748602) (lf 12953329823) (lf 12953329823)) (node (lf 141300197728441) (lf 9298023798844391161900) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777095) (lf 13959299114) (lf 131407277777095) (lf 131407277777095)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3342681) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 7822122132363240767512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 12013649934) (lf 1712209) (lf 1712209)) (node (lf 8657952849) (lf 7674584212968361459744) (lf 8657952849) (lf 8657952849))) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 6862945485923151052828) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1112511166905303108) (lf 14967070931) (lf 14967070931)) (node (lf 136905641238713) (lf 9445795923012080205892) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022454287) (lf 783720902490964012) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 6641602578033813061672) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 106993846205060452603936802) (lf 107761669537806) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 140203773386943)) (node (node (lf 29140078370853) (lf 1116998270033264704) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 954858784957300782) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 108864805060676) (lf 66527500754985) (lf 66527500754985)) (lf 3178785)))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1026937276360065108) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 8486466149786613104704) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 140751448047696) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 3424615) (lf 352267) (lf 352267)) (node (lf 3154436111) (lf 7084324427007554584600) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206597) (lf 16577593424) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 846766893926006820) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 963856091493089308) (lf 3825475609) (lf 3825475609)) (node (lf 12953526453) (lf 7084333436405832597532) (lf 12953526453) (lf 12953526453)) (node (lf 138553297944788) (lf 1112516666208354398) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846119099) (lf 8707908152260916215888) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218043535) (lf 109962840858670) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 1035937876733116456) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 130852219371546) (lf 130307766132963) (lf 130307766132963)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 125357412614240) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 9150548947436481200212) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639781) (lf 7231817309306648477710) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10738581640) (lf 3219847) (lf 10738581640) (lf 10738581640)) (node (lf 532527) (lf 7822284261949826400280) (lf 532527) (lf 532527)) (node (lf 1108007568553951382) (lf 1044933529370951694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 1062957271447273514) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 7822284264148849655836) (lf 105016045559963) (lf 105016045559963)) (node (lf 139652943790294) (lf 129751499767816) (lf 139652943790294) (lf 139652943790294)) (lf 139105067180221)) (node (node (lf 53328528777241) (lf 954870335466537012) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 900815594528817196) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 107763145932836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 1144040762276560998) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 846775145363636232) (lf 1925259) (lf 1925259)) (node (lf 131407411994799) (lf 9445453626350655242266) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3557007379) (lf 878296495538143256) (lf 3557007379) (lf 3557007379)) (node (lf 4094074917) (lf 8486529178191163850776) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248285167640) (lf 135802839924778) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1040503) (lf 8191345268403510935620) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 954855489308098600) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 9150620974244193681436) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838173) (lf 8117504215927661133832) (lf 8657838173) (lf 8657838173)) (lf 9335178535360133824700)) (node (node (lf 864779649745649816) (lf 1026927929907249210) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526567) (lf 15838576682) (lf 131407143526567) (lf 131407143526567)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 7084261376612771282968) (lf 4094009387) (lf 4094009387)) (node (lf 102157552558725185994768402) (lf 16577151002) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657936465) (lf 7674728328156437577760) (lf 8657936465) (lf 8657936465))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 756690505747988508) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 1112518863486812228) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 8707800060372300988486) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636696870927) (lf 837764098019508268) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665325) (lf 774711501327269928) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 122055320911886) (lf 15772475619) (lf 15772475619)) (lf 9445881518900173848766)) (node (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459212463387459588) (lf 837768493180338228) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121032745) (lf 127556503011396) (lf 8121032745) (lf 8121032745)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1135023663659057236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 1144019866924875840) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7181459499) (lf 130856648556636) (lf 7181459499) (lf 7181459499))) (node (node (lf 9961593097067773902854) (lf 3211631) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 774702705234247704) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497220) (lf 16577708126) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023603) (lf 7305757420083579682852) (lf 2023603) (lf 2023603))) (node (node (lf 87971199107208) (lf 1026927927893983260) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953526441) (lf 6862999529118679597084) (lf 12953526441) (lf 12953526441)) (node (lf 138553297895580) (lf 78074452492296) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889492541) (lf 9445804936808404729936) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843104918) (lf 963877534318641198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 954855486422417448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681061) (lf 103364830920736) (lf 130307497681061) (lf 130307497681061)) (lf 8657838145))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 138547794247776) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 1144050653250650208) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138554371817700) (lf 882783596853936142) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114359947870344) (lf 3539325) (lf 114359947870344) (lf 114359947870344)) (node (lf 532521) (lf 9371810764144247308312) (lf 532521) (lf 532521)) (node (lf 6510272597) (lf 882803943993278496) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 1153049056546455594) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618172539944263818) (lf 1135014319085289502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 109961632546844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 8191047997842755108872) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224719037)) (node (node (lf 10625756950164884652056) (lf 1026927929504596020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 810742497369554988) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 122056797306916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 1144052856904466556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449747535) (lf 990890333439754248) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 8707745992987516633114) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704687641) (lf 864774700667502616) (lf 5704687641) (lf 5704687641)) (node (lf 846777897163571364) (lf 7822131141761518780444) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869907) (lf 1112496872717058108) (lf 6241869907) (lf 6241869907)) (node (lf 2089207) (lf 8560289157077627813956) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 107213658783784) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 6862945487022662680606) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 8560280116893024223240) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634616894)) (node (node (lf 6644080675) (lf 109964250579008) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620096901280) (lf 9371909854331165917228) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9076870068535266394278) (lf 108864268189756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 6420223625954293252120) (lf 4094009381) (lf 4094009381)) (node (lf 14698602707) (lf 1466410) (lf 14698602707) (lf 14698602707)) (node (lf 1056873) (lf 7674737335355692335136) (lf 1056873) (lf 1056873))) (node (node (lf 14429642899) (lf 774704907143184412) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 9297915703657241051164) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 936857586157355078) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 8707854103567829532742) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615255) (lf 109962706640940) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 900822191330246696) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 140747018862606) (lf 1876069) (lf 1876069)) (lf 70927023841345)) (node (node (lf 88255274414894044227608580) (lf 13423370336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111478853765) (lf 9298023803242437673012) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 114362497499206) (lf 136904835915977) (lf 136904835915977)) (lf 3260709))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 136352865214584) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 954865382027067450) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 130855172161606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342651529) (lf 3309923) (lf 11342651529) (lf 11342651529)) (node (lf 129754989961380) (lf 756688306724732952) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241820755) (lf 13154803780) (lf 6241820755) (lf 6241820755)) (node (lf 958563) (lf 9445669802431304302624) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 900814493943431196) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 990906279244038224) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 8191345275000580702288) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 1026927928967725100) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557073053) (lf 864783493874843688) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 107762474844186) (lf 59930162274341) (lf 59930162274341)) (lf 8658083905))) (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 1026938372113596502) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147973) (lf 117661166731350) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943843) (lf 140752387571806) (lf 16040943843) (lf 16040943843))) (node (node (lf 11745222791) (lf 3424627) (lf 11745222791) (lf 11745222791)) (node (lf 130854635823246) (lf 900815593186639896) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839052823) (lf 15839158380) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 8707745998485074772004) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9150395794262824747036) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 103363220307976) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 8781713156148537688168) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022470681) (lf 1116999921649516590) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 1026913080728879144) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 122056528871456) (lf 134705812644037) (lf 134705812644037)) (lf 141304291885304))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 1117018065000661092) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 12013600776) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 7896161310237346398232) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 936847139790258212) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 8560181070686570725444) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477275) (lf 783718703467708456) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 954848889352650780) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338129) (lf 8117306057544056471560) (lf 6510338129) (lf 6510338129)) (lf 139104664527037)) (node (node (lf 106113677910173) (lf 864793392365174842) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 900825490133614636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118798886) (lf 12616957994) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 6862891440528599253016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1071955126732570632) (lf 7449862223) (lf 7449862223)) (node (lf 7449976913) (lf 8560289133987883630618) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981059645284696068) (lf 963877532842246168) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 93696104730989123072213014) (lf 6346436651858344083484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 936856486645727300) (lf 14832853203) (lf 14832853203)) (node (lf 8658034793) (lf 8781695121958818873412) (lf 8658034793) (lf 8658034793))) (node (node (lf 120958896808090) (lf 1116999921246863400) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570810925) (lf 774706003769131038) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 90169483231246) (lf 6913040483) (lf 6913040483)) (lf 141304358756543)) (node (node (lf 1017911383462019235) (lf 1026926277485690944) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 811075) (lf 864786792409727022) (lf 811075) (lf 811075)) (node (lf 57731273498665) (lf 129754989428796) (lf 57731273498665) (lf 57731273498665)) (lf 3359007)))) (node (node (node (node (lf 286727) (lf 3309873) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 116557561462868) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512300269574) (lf 954868680561950784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1049465172316979368) (lf 127557308317776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9297915701458217795608) (lf 1433647) (lf 1433647)) (node (lf 696389) (lf 13959299123) (lf 696389) (lf 696389)) (node (lf 2056437) (lf 8781650066171335786528) (lf 2056437) (lf 2056437))) (node (node (lf 3825410057) (lf 109964250284060) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 8486276978811053899804) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 1062970470351863900) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816731) (lf 8707863116264642429008) (lf 17114816731) (lf 17114816731))) (node (node (lf 87421577519247) (lf 1144021519279570988) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 963880282695057448) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598382910851810972958756) (lf 122056126218266) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 70926889590849))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 1135024766928781398) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 1117018065336205412) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 130857722298476) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026924169) (lf 3408249) (lf 14026924169) (lf 14026924169)) (node (lf 385069) (lf 837753100017549336) (lf 385069) (lf 385069)) (node (lf 118211661586583) (lf 17181335680) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 8781650068370359042084) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957989897477251082) (lf 864777999202385950) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064422427) (lf 837755299040804892) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099679) (lf 120955406614536) (lf 122610245099679) (lf 122610245099679)) (lf 141304224768221)) (node (node (lf 53328528793625) (lf 878304193998700596) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 8486529186987256873000) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 140748226822176) (lf 134706081079461) (lf 134706081079461)) (lf 141304157634752))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 1144039662764933220) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925315) (lf 806229004821676040) (lf 1925315) (lf 1925315)) (node (lf 8523735087) (lf 8707908115977032499214) (lf 8523735087) (lf 8523735087))) (node (node (lf 945853788618670227) (lf 711652313336627224) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 1071955128611618852) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 8117504248913009967172) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 864783496760524840) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 1134992876326617116) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 8560172030501967134728) (lf 53332689952801) (lf 53332689952801)) (lf 9445872513900345131196)) (node (node (lf 10805813401) (lf 102263910301754) (lf 10805813401) (lf 10805813401)) (node (lf 141300197728417) (lf 9371810775139363586092) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777063) (lf 14764703786) (lf 131407277777063) (lf 131407277777063)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 702645111196188696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 184724396580942) (lf 9530433550) (lf 184724396580942) (lf 184724396580942)) (node (lf 1056879) (lf 1153009474127347744) (lf 1056879) (lf 1056879))) (node (node (lf 2080563219) (lf 1026927927625547800) (lf 2080563219) (lf 2080563219)) (node (lf 1515671) (lf 7084306414808068325404) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 1044942877702815812) (lf 16846151899) (lf 16846151899)) (node (lf 141303956185273) (lf 8117504250012521594950) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52229017165851) (lf 878297596391964716) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 108861181181966) (lf 15504023779) (lf 15504023779)) (lf 9445881521099734106334)) (node (node (lf 55528357437477) (lf 1116999922857476160) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 9298113871936450363438) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 114362363281476) (lf 8121032805) (lf 8121032805)) (lf 3211553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1035944475614822484) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520135) (lf 1035933474257371200) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 122060555403356) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3457383) (lf 1171595) (lf 1171595)) (node (lf 4228243471) (lf 900814493674995736) (lf 4228243471) (lf 4228243471)) (node (lf 1098999269653364932) (lf 14765416540) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 882795691481841700) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929289) (lf 85771235885084) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 7822203199355556839452) (lf 12416622761) (lf 12416622761)) (node (lf 121510666338460) (lf 1112519965414375528) (lf 121510666338460) (lf 121510666338460)) (node (lf 9372081034554964132026) (lf 8781695128555888640080) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592719) (lf 109964250431534) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 1117002670025932840) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 140747824168986) (lf 128108474425541) (lf 128108474425541)) (lf 8658034785))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 126456924258400) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 1117009263874277460) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900350637) (lf 8707556835206096961550) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 114359947870344) (lf 3391869) (lf 114359947870344) (lf 114359947870344)) (node (lf 4362444841) (lf 864774697781821464) (lf 4362444841) (lf 4362444841)) (node (lf 1108003719927611542) (lf 1062947927880466446) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 1071964470836232234) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407060603027) (lf 86870747512862) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001394393243) (lf 864776896805077020) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610177982622) (lf 130851011411976) (lf 122610177982622) (lf 122610177982622)) (lf 139105067049149)) (node (node (lf 53330676293661) (lf 963877534721294388) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 783720899605282860) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 108862657576996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 1135043454868357240) (lf 128105521160329) (lf 128105521160329)) (node (lf 128657491771530) (lf 882803942382665736) (lf 128657491771530) (lf 128657491771530)) (node (lf 140203773485231) (lf 7231970438291049119770) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687635) (lf 783709907374686232) (lf 5704687635) (lf 5704687635)) (node (lf 93091568025198314593337380) (lf 9150611964845915668504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956256280) (lf 114361222430762) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974951) (lf 8560280149878373056580) (lf 974951) (lf 974951))) (node (node (lf 6241624093) (lf 954870334661230632) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 8560226073697495678984) (lf 6510321697) (lf 6510321697)) (lf 9445872510601273245884)) (node (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 954857685445673004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 127008828350631) (lf 15972810794) (lf 127008828350631) (lf 127008828350631)) (lf 3227925))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234859) (lf 7822131139562495524888) (lf 7315234859) (lf 7315234859)) (node (lf 14430150867) (lf 12013797408) (lf 14430150867) (lf 14430150867)) (node (lf 1056877) (lf 8191237162221244547104) (lf 1056877) (lf 1056877))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 1071964475467087940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 8781587036667273412678) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915343) (lf 878304193461829676) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665309) (lf 9150359772062875484200) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 127552879132686) (lf 15504007331) (lf 15504007331)) (lf 9408965512754617893054)) (node (node (lf 88255274414894044227608610) (lf 116561655455828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221259480481796) (lf 9297996781644673400884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835916005) (lf 129755526299716) (lf 136904835916005) (lf 136904835916005)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1135023667417153620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 9298276011418640646208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8255266859) (lf 140752253354076) (lf 8255266859) (lf 8255266859))) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 8412490000317058220056) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364932) (lf 15570108467) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 8117414159328276348964) (lf 2056419) (lf 2056419))) (node (node (lf 101165808427158) (lf 1035935127148740636) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526425) (lf 7084360458003596869660) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 84671522357256) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 8707863122861712195676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140627843104910) (lf 95666840535086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 9150539916047970631720) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 107762877497376) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002361))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 138551552344160) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747592) (lf 1144052852273938528) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 936826793187688462) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13959954568) (lf 3359103) (lf 13959954568) (lf 13959954568)) (node (lf 1369129474180087848) (lf 954873082366558232) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8120885333) (lf 98417296883748) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 8117450201319434911804) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618171440365453450) (lf 1144021518340046878) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1026930676673052700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 7231844327605877866504) (lf 6510338141) (lf 6510338141)) (lf 141304224653533)) (node (node (lf 87046201075363972919820312) (lf 1035935128759353396) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 127554355527716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 5829873772398985314328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465167) (lf 999897532694511624) (lf 5436465167) (lf 5436465167)) (node (lf 139654017663150) (lf 9445624763136495632410) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5704687645) (lf 878307490654584856) (lf 5704687645) (lf 5704687645)) (node (lf 9002857885867424759972) (lf 7895918118056491204636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255152219) (lf 990895284127760444) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 8707863109667572662340) (lf 2023655) (lf 2023655))) (node (node (lf 121508719763613) (lf 1026913083346157608) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 7084306415907579953182) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 8781641045777941495816) (lf 8657838161) (lf 8657838161)) (lf 141304358985967)) (node (node (lf 2886000675) (lf 954870336271843392) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1116987273641721900) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 114361826410556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315234853) (lf 7084306412609045069848) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 2023466) (lf 14430134419) (lf 14430134419)) (node (lf 860241) (lf 8191291205416773091360) (lf 860241) (lf 860241))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 6420241642551826022428) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1112503470458011718) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615723) (lf 9445723866517553774662) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521357615247) (lf 109964250415148) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 7896044225443127574568) (lf 139100906021021) (lf 139100906021021)) (node (lf 55531981545509) (lf 87971265249306) (lf 55531981545509) (lf 55531981545509)) (lf 8658083961)) (node (node (lf 95119098552483) (lf 125357748478052) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907571875973) (lf 954873084245606452) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915945) (lf 120959567364166) (lf 136904835915945) (lf 136904835915945)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 138551888470140) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 1135009369001033786) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 140750776959046) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490135177) (lf 3375461) (lf 13490135177) (lf 13490135177)) (node (lf 15839109284) (lf 8412471985918548705304) (lf 15839109284) (lf 15839109284)) (node (lf 6241820741) (lf 13154312260) (lf 6241820741) (lf 6241820741)) (node (lf 1007715) (lf 8191345248612301635616) (lf 1007715) (lf 1007715))) (node (node (lf 2214797335) (lf 864776899690758172) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 999913478498795600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 8707854109065387671632) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282383) (lf 1035935128222482476) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 8412580081105698816040) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328208785445) (lf 108861986488346) (lf 64328208785445) (lf 64328208785445)) (lf 70927023611969))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 1035945575461994582) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 129757942218856) (lf 16846282987) (lf 16846282987))) (node (node (lf 11745353871) (lf 3539315) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 7084360455804573614104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038389123694614) (lf 16577822828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 9445615761434799013924) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 878294296917508126) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 9297969746852769595420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 107761266884616) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672121417788) (lf 9445804950002544263272) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 35736342749213) (lf 1135014320159031342) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341855) (lf 1035920280117837864) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 127554087092256) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410560))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 1135032459752079460) (lf 7046766601) (lf 7046766601)) (node (lf 876635) (lf 9127780360) (lf 876635) (lf 876635)) (node (lf 7449960551) (lf 8781541969884674048014) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 107213926793227) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 954846690329395224) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 1112503468176310308) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 8707755023276515573828) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521691) (lf 878300894658461736) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026797) (lf 963856088607408156) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 9445471630853560107016) (lf 8657838175) (lf 8657838175)) (lf 139104664395965)) (node (node (lf 10805829785) (lf 878307492936286266) (lf 10805829785) (lf 10805829785)) (node (lf 106115691421857) (lf 7896071249239915102252) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 13153894442) (lf 131407277777123) (lf 131407277777123)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3227993) (lf 10134610055) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989263) (lf 1153019920025387016) (lf 6375989263) (lf 6375989263)) (node (lf 909421) (lf 9445777885523826507802) (lf 909421) (lf 909421))) (node (node (lf 10182981059645553131524) (lf 83572212629528) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1515699) (lf 6420223628153316507676) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 990899682174271556) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 9445777908613570691140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120958896832669) (lf 1135014319756378152) (lf 120958896832669) (lf 120958896832669)) (node (lf 68723570810909) (lf 9371720695450234617886) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181475939) (lf 9529802766) (lf 7181475939) (lf 7181475939)) (lf 140204578824415)) (node (node (lf 1351717) (lf 1026927930309902400) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 954873083842953262) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 130854501072956) (lf 8121032807) (lf 8121032807)) (lf 3440927)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 125905424130181) (lf 116561319559252) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736546106338197510) (lf 8486457142587358347328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129196200) (lf 129756331606096) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 122891) (lf 3359079) (lf 122891) (lf 122891)) (node (lf 3154468879) (lf 6420241640352802766872) (lf 3154468879) (lf 3154468879)) (node (lf 6241820741) (lf 13960110160) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 9445777888822361391136) (lf 2007267) (lf 2007267))) (node (node (lf 204809) (lf 954848892238331932) (lf 204809) (lf 204809)) (node (lf 8120639529) (lf 9150359765465805717532) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 1071977669606621276) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 8781650092559614853200) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 878300895061114926) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 109962437853224) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678058756990325784612) (lf 127553684439066) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 8658067553))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 1117019164847833190) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 140753327095916) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071631) (lf 3449251) (lf 14027071631) (lf 14027071631)) (node (lf 4362461225) (lf 9150422813661565763608) (lf 4362461225) (lf 4362461225)) (node (lf 122609976533143) (lf 17181892736) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 990899676335603754) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957988797898440714) (lf 878307491057238046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 9297996768450533867548) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 122054918258696) (lf 140202699612319) (lf 140202699612319)) (lf 141304224768189)) (node (node (lf 53330676293663) (lf 878307492533633076) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 9150611973642008690728) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 11006197796) (lf 130307497435301) (lf 130307497435301)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3260747) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 1117019164512288870) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 806234502379896840) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 8781713106670514438158) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3556974611) (lf 878288798956634136) (lf 3556974611) (lf 3556974611)) (node (lf 33538930286629) (lf 1116976278525444120) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956272724) (lf 1153019921904435236) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443416757) (lf 8191291225207982391364) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093911069) (lf 878307491728326696) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 1144000075715575836) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 8707745983091911983112) (lf 70925010329633) (lf 70925010329633)) (lf 9445872513900345000124)) (node (node (lf 12953329821) (lf 107214866743354) (lf 12953329821) (lf 12953329821)) (node (lf 141300197695649) (lf 954873083708735532) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 14898937898) (lf 128108608413863) (lf 128108608413863)) (lf 3326223))) (node (node (node (lf 13356032135) (lf 3195229) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9297861658262689251352) (lf 1417261) (lf 1417261)) (node (lf 1712328) (lf 16577052686) (lf 1712328) (lf 1712328)) (node (lf 909393) (lf 8191201133424225517600) (lf 909393) (lf 909393))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 900812294920142876) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1112516664463523908) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 8191291226307494019142) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165839) (lf 810742500255236140) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 900814494748737576) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 114358739402766) (lf 15772459235) (lf 15772459235)) (lf 9445881521099734106302)) (node (node (lf 55528894308389) (lf 1135012668542779456) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1135002771931267118) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 120959433146436) (lf 7047258153) (lf 7047258153)) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 1117009265149542484) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 1116998268757999680) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 127558113624156) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269899) (lf 3506535) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 7822194189957278826520) (lf 7449468943) (lf 7449468943)) (node (lf 120960574963908) (lf 16577691740) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023651) (lf 936838887815594020) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349897) (lf 107212853477404) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 9150368772665060474908) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944732) (lf 1153049059969204328) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 9445777915210640457808) (lf 2072701) (lf 2072701))) (node (node (lf 7010483411371519295630) (lf 954870335063883822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 1135017068535447592) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 90170691190816) (lf 128108474425509) (lf 128108474425509)) (lf 8658034753))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 136348770959456) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747652) (lf 1117010363385905238) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 8781343811501069385742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13959807112) (lf 3416479) (lf 13959807112) (lf 13959807112)) (node (lf 368681) (lf 8412580072309605793816) (lf 368681) (lf 368681)) (node (lf 1108007568553853078) (lf 1112518859862933518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 1044949469739221034) (lf 8389566517) (lf 8389566517))) (node (node (lf 6862900449933387776138) (lf 107212987695134) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 9150449837458353291292) (lf 138001528610971) (lf 138001528610971)) (node (lf 139652943790238) (lf 140746616209416) (lf 139652943790238) (lf 139652943790238)) (lf 141304224719085)) (node (node (lf 53330676293657) (lf 107214464090164) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 6862999537914772619308) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 114360215797796) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465223) (lf 1112496869227397128) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 9445579727140221845530) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007385) (lf 878297595049787416) (lf 3557007385) (lf 3557007385)) (node (lf 103916265447589) (lf 9150620972045170425880) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 130853897093162) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 8707854102468317904964) (lf 974935) (lf 974935))) (node (node (lf 103914654638235) (lf 963877533915988008) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860061) (lf 9372062967922403770396) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 8707800026287440527368) (lf 70925010313297) (lf 70925010313297)) (lf 2089087)) (node (node (lf 2617548835) (lf 1135009370007896122) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231151776) (lf 9150539918246993887276) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407143297191) (lf 17180917802) (lf 131407143297191) (lf 131407143297191)) (lf 3277077))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124898341) (lf 711652310450946072) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586323) (lf 16577200160) (lf 14698586323) (lf 14698586323)) (node (lf 893009) (lf 8560172043696106668064) (lf 893009) (lf 893009))) (node (node (lf 14429659287) (lf 756690508633669660) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 1112519962998456388) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 9445669823322025230406) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86441664369572614550798358) (lf 864785695783780396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 783718700582027304) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442787) (lf 129751902421006) (lf 15772442787) (lf 15772442787)) (lf 2105473)) (node (node (lf 88255274378863047984037892) (lf 116561655914580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 7822284277342989189172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608659657) (lf 130855037943876) (lf 128108608659657) (lf 128108608659657)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1144030866671910996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9372062987713613070400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 127558247841886) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598986) (lf 3457393) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 104465350049934) (lf 9150359763266782461976) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283844) (lf 15570722920) (lf 134155184283844) (lf 134155184283844)) (node (lf 2056403) (lf 7305793448880598712356) (lf 2056403) (lf 2056403))) (node (node (lf 101165338640520) (lf 1116978478823964700) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 900818891990007836) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 87970057289736) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329235005) (lf 9445732885811436437596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140627843072142) (lf 107214061436974) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 108862389141536) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002305))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 2751766537) (lf 139651063988320) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249731208) (lf 9150621013826612281444) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371817644) (lf 9445579720543152078862) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 963880281621315608) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 846775147242684452) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 8560172059089269456956) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618172539877081226) (lf 774711497837576203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 1035937875927810076) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 9445453616455050592264) (lf 53332690051153) (lf 53332690051153)) (lf 141304224653501)) (node (node (lf 10625756967207516225564) (lf 1116999922052169780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362575905) (lf 7084387488397454164012) (lf 4362575905) (lf 4362575905)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3162451) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 6198808653873847435288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6375989319) (lf 1044933528968298504) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 8191291202118238208026) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10182836931263069306884) (lf 109964250251288) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098981675520925874) (lf 711654509474201628) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869851) (lf 1071960077420576828) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 8781650085962545086532) (lf 2023639) (lf 2023639))) (node (node (lf 103364831715482) (lf 1026927928699289640) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738221912093) (lf 756691605259616286) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510223393) (lf 9445777875628221857800) (lf 6510223393) (lf 6510223393)) (lf 141304358985951)) (node (node (lf 6644129827) (lf 963877535526600768) (lf 6644129827) (lf 6644129827)) (node (lf 565315) (lf 1144008871808598060) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 120958896275516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244315))) (node (node (node (lf 10268778631) (lf 3318163) (lf 10268778631) (lf 10268778631)) (node (lf 7315365933) (lf 900812294651707416) (lf 7315365933) (lf 7315365933)) (node (lf 14698569875) (lf 12617932860) (lf 14698569875) (lf 14698569875)) (node (lf 1056849) (lf 8560226086891635212320) (lf 1056849) (lf 1056849))) (node (node (lf 14429708439) (lf 810733704162213916) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 6641602571436743295004) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 1044943977214443590) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 8781695123058330501190) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282395) (lf 954870334929666092) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 837761896110571560) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 90170288537626) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808609)) (node (node (lf 125905424130211) (lf 125357748936804) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276696404162) (lf 1135006070466150452) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 122059079008326) (lf 128108608430249) (lf 128108608430249)) (lf 3162411))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 139651400097918) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 954873085050912832) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 120960238452816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490266249) (lf 3391845) (lf 13490266249) (lf 13490266249)) (node (lf 15839232173) (lf 8486258962213521129496) (lf 15839232173) (lf 15839232173)) (node (lf 7852499029) (lf 13289021510) (lf 7852499029) (lf 7852499029)) (node (lf 111830139851395718072385586) (lf 8560289137286418513952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797321) (lf 878307490923020316) (lf 2214797321) (lf 2214797321)) (node (lf 8120639541) (lf 7895981168451274506268) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 1112516665268830288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 9445723872015111913552) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326799) (lf 1116999921515298860) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 9371810772940340330536) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280644) (lf 114359544709146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 8658067577))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 1035945575126450262) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035271) (lf 1117010368754810966) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126030764565946594) (lf 130857453863016) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 783713206178758790) (lf 3252619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154485289) (lf 7084387477402337886232) (lf 3154485289) (lf 3154485289)) (node (lf 122609976631495) (lf 15973376110) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 8117504231320823922724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 783713205909569566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 108860778528776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 114852675792886373586534460)) (node (node (lf 53328528793629) (lf 1144021519413788718) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 1116985074618466344) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 129753110380576) (lf 128108474179749) (lf 128108474179749)) (lf 141304291885248))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 1135032463510175844) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519692063621130) (lf 16577003528) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8523735143) (lf 8707854072781503954958) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 702645114081869848) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 9150539907251877609496) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 1044933530847346724) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 8781541999571487998020) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878299) (lf 837761898996252712) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338081) (lf 990866690986557448) (lf 6510338081) (lf 6510338081)) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 109964250529850) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 864785692898099244) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643271) (lf 13288128554) (lf 128108608643271) (lf 128108608643271)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267570048622602) (lf 900805697581842456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731087) (lf 9529876494) (lf 7449731087) (lf 7449731087)) (node (lf 909417) (lf 7231862355198526914592) (lf 909417) (lf 909417))) (node (node (lf 10182981059645553180676) (lf 107212585041944) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564857) (lf 6641584557038233780252) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 999906881429028932) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283625) (lf 8781713136357328388164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 864777996316704798) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181492323) (lf 103363622961166) (lf 7181492323) (lf 7181492323)) (lf 140204578693311)) (node (node (lf 55528088969251) (lf 1035935129564659776) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 109962840506414) (lf 1630403) (lf 1630403)) (node (lf 7047274537) (lf 140750105870396) (lf 7047274537) (lf 7047274537)) (lf 3490079)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 1026937272601968724) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 963875879816708160) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 130855843250256) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 6641602569237720039448) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 13959618640) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 9445795903220870905888) (lf 2007251) (lf 2007251))) (node (node (lf 2214797321) (lf 954870333855924252) (lf 2214797321) (lf 2214797321)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 1153042462899437660) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 9445732879214366670928) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076303) (lf 878307492130979886) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 1026930677478359080) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304034852) (lf 129752707727386) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 8658067521))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 125353654517856) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 963886874932985940) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389500973) (lf 140753461313646) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071625) (lf 3187075) (lf 14027071625) (lf 14027071625)) (node (lf 385065) (lf 900825488791437336) (lf 385065) (lf 385065)) (node (lf 1108007568553951430) (lf 936847138313863182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 1044942872669356074) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897410068490) (lf 109964250300446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 900825489059872796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 127552476479496) (lf 140202699579551) (lf 140202699579551)) (lf 139105067180253)) (node (node (lf 35736342732825) (lf 109964250480692) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 103365099356196) (lf 134705543946405) (lf 134705543946405)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 98415417835528) (lf 1794187) (lf 1794187)) (node (lf 140203773485287) (lf 9445795893325266255886) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704458259) (lf 878294296514854936) (lf 5704458259) (lf 5704458259)) (node (lf 3825639461) (lf 1134990677303361560) (lf 3825639461) (lf 3825639461)) (node (lf 1549291054145634328) (lf 107764152565802) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 991351) (lf 8560226106682844512324) (lf 991351) (lf 991351))) (node (node (lf 6241394717) (lf 109964250382376) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860085) (lf 9150611967044938924060) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 9445615746041636225032) (lf 6510321745) (lf 6510321745)) (lf 9445872513899808129212)) (node (node (lf 12953329817) (lf 1026922978950807610) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305118368) (lf 109962706288684) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143526599) (lf 15570108458) (lf 131407143526599) (lf 131407143526599)) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 6346391613663047041048) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 12013748250) (lf 5839167571) (lf 5839167571)) (node (lf 893033) (lf 7305793446681575456800) (lf 893033) (lf 893033))) (node (node (lf 10268893331) (lf 1116976279800709144) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 7822176177757792567324) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 1062957276212330564) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 8560226107782356140102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 17044242358287) (lf 878300894926897196) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472891) (lf 7822194198753371848744) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 120955809267726) (lf 15369789603) (lf 15369789603)) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 1135014321366990912) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221260487139394) (lf 7084387492795500675124) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500738601) (lf 122058944790596) (lf 66527500738601) (lf 66527500738601)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1117009268907638868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 1135012667535917120) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449960491) (lf 129757136912476) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 7895981166252251250712) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283858) (lf 14899634270) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 7231970443788607258660) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635278472) (lf 1026906486276390940) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 9297942725255005323292) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 1153057309863182440) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 9445795929609149972560) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191075032088930599054) (lf 963865987097739310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 7896161319033439420456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681093) (lf 10737762336) (lf 130307497681093) (lf 130307497681093)) (lf 70926620958785))) (node (node (node (lf 73733) (lf 3260741) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 136352529055840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 1135043453861691488) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 7231844330904412749838) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13959954574) (lf 3441021) (lf 13959954574) (lf 13959954574)) (node (lf 532525) (lf 9298023787849274884120) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 936847139119169562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 1153035862406725674) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043492070650799079562) (lf 1026907585788018718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 9298023790048298139676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652943757470) (lf 8707502788712033533960) (lf 139652943757470) (lf 139652943757470)) (lf 141304224719069)) (node (node (lf 10625612834976808796184) (lf 1026919680415924276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 120957285662756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3260753) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 1144050657881211000) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6376005711) (lf 891811141637423112) (lf 6376005711) (lf 6376005711)) (node (lf 139654017663206) (lf 8191237158922709663770) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5704491033) (lf 878300893584719896) (lf 5704491033) (lf 5704491033)) (node (lf 134702859460773) (lf 7084261378811794538524) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 882808893070671932) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 8781641078763290329156) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682651) (lf 92368305651752) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977645) (lf 9372080982320913285148) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 9445669789237164769288) (lf 53332555735073) (lf 53332555735073)) (lf 115457138711704186634747966)) (node (node (lf 2885984291) (lf 1144021520219095098) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119008) (lf 963864884700430380) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266394310) (lf 107764756545596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326229))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403964965) (lf 6346436649659320827928) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 12013830180) (lf 14295916691) (lf 14295916691)) (node (lf 8657903697) (lf 8707745996286051516448) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 1153029268759904324) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8191345269503022563398) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 878307491996762156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 900818892795314216) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 130851414065166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8658083965)) (node (node (lf 88255274414894044026257412) (lf 117661167542358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 864790090944610356) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 140750642741316) (lf 128108608659625) (lf 128108608659625)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 117657073090646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9372081002112122585152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726115) (lf 129757271130206) (lf 15906726115) (lf 15906726115))) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130854635823270) (lf 9297933715856727310360) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 15570231400) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8117450188125295378468) (lf 2056371) (lf 2056371))) (node (node (lf 828750302635278472) (lf 1116999920441557020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 7822230220953321111580) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 90169080578056) (lf 53332690001951) (lf 53332690001951)) (node (lf 68726792364093) (lf 8781695135152958406748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140077751713934) (lf 1026916381881040942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 963862685677174824) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132933) (lf 114359947362336) (lf 130307766132933) (lf 130307766132933)) (lf 141304358969537))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1035953271707844708) (lf 7046766629) (lf 7046766629)) (node (lf 647235) (lf 9372081032898448162936) (lf 647235) (lf 647235)) (node (lf 1135037413930598572) (lf 8191237152325639897102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 188435) (lf 3408255) (lf 188435) (lf 188435)) (node (lf 483379) (lf 109961364111384) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 882803944261713956) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 9445615774628938547260) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 774711504212951080) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 1117002669220626460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 6936714436824497684488) (lf 70925010329693) (lf 70925010329693)) (lf 141304224522429)) (node (node (lf 10625756967207516209176) (lf 1135014320561684532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8657575997) (lf 837764095133827116) (lf 8657575997) (lf 8657575997)) (node (lf 61029942616135) (lf 130852890460196) (lf 61029942616135) (lf 61029942616135)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 58827831877675) (lf 6346382606463792283672) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1112516660436992008) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 9445669799132769419290) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981046451145162756) (lf 954846693215076376) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1098979476296319140) (lf 9150296715071022415900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 891820490371940420) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 9445732872617296904260) (lf 2039929) (lf 2039929))) (node (node (lf 120957017759898) (lf 1035935127954047016) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723839311917) (lf 6420241643651337650206) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838113) (lf 84671925010446) (lf 8657838113) (lf 8657838113)) (lf 141304358887647)) (node (node (lf 11208532131) (lf 105562445185088) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 9372062976718496792620) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 122058407919676) (lf 1908841) (lf 1908841)) (lf 3277083))) (node (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 16577429564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380159482921549904) (lf 8707800039481580060704) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 6862963500321660567580) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 1112516664597741638) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 9445777909713082318918) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326811) (lf 107213927219244) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138589) (lf 900825489865179176) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971941) (lf 10335109146) (lf 59930430971941) (lf 59930430971941)) (lf 70927023808577)) (node (node (lf 99517413499043) (lf 126457260564582) (lf 99517413499043) (lf 99517413499043)) (node (lf 954873085387358340) (lf 864793389479493690) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835899593) (lf 127556637229126) (lf 136904835899593) (lf 136904835899593)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p36163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc0df50778922123c8334ff58dba3fd283ac10901bd41ce21780b0896714c436e80fd09651f4e45387d28fb31f644578830a0e308a414f506f821a01ee01b807aa0db20cc3f54339858a0ce2835c7d9115e1fa2834c4e10a291fc641287f0a0cf41942294ff38dba3fca832c6250c461a9a831c187206141060499040a0c30ef40de505f805e114a82ec2eb05da12ca82dc7690a6941663af865aa0af1b1435350558e0e0ce2829c3eb0d4d41462a3810f037d208e19583688ffb22c441147918f221ff2827c31b079d413629f8502a0970c641e847ef91361fba824c8b110d9411e23480baa08b13a4821c6dd09654106053805d017540fe2709030a07b138429a503b8d8a1d2a81cc6dd0db214e281bc6dd0db214c281ac2f10d461762374c6e90d4d40ce165821c8fbf226c3ef50318ebe14d2817c04501151cb639687390d4d40b614e865ea0570f1c1e68300a0530b241638032a04f153c2ae8e84a04b1724211841a901721f44054f1d830e14ca787c85b10ea11ac22085009e0f409478385430a9e3c72783d0251e0e14ec78750258a8a156c2a88f02a04706040c283008447088c7945021808e100a80fc31f023d40762268532a03703e425848178db20ecc40b476f8db21dba80cc3790e0e1d2a80bc2c3062a0b7280ac15b092d27a603a87c58f8a1e4645787b8833727a40cd87911469404e17582e7033d213e4278446a02320cc42946f18dae1bc2807c0931fc5127636b849c8f7b229c3de500d89021442805c44f0a6a06542984f518dae3d42803c0f1200e046a7f8c09501263fc27e3c3231ea124ce2368093010a02c20cac09501260eac07e81949197232c4ef893311c9232e7e388cb11b13f1e0da8fc6a01303c408d432f857e0cba803c0950126401617582e70329209e41388bb917a22ea801c093016d27a60cd89e8a0031b5c19086ee9fff137c0b981289ffb0bdc1eb4ffb839a0f527fcc7c7106722c44194ff78d7e3e6224ec60509393fd607e8ff388e612ca7f8c3b5053a0bec0ca4fef9082229c3e44fed90ee22bc428482d905a20bc45c4811915a2042465c1ad119524ce0d481b512653fae114829d05ce095a7f4c3b505393f9e04a80931b4635ec0b98d609fcb08b42ed4fe387523f6a7f0c5910d4d3eae36b83211f553f7e36b86010ddd3f7636b8faa9fb708a414e4fd98d3a1d327ebc3b70cb13e9e7d387950f26277a7eac3ad07a13f4e36382de9f97054c6c4481587663f2a3dac7b510293f4636c87010ed53f3e3ca89049f7f02547df80950282053c6c44fcd85860e0418886c705b93f2e04a82c50e1a0cfa7e4c6c30e993f1e0d5892a85c30b0c1704337812a0b1419b4fc58e021d2a7e1c2810c6e08727e0c2c306220b724f6c80f1155066e0cd8a390f16277a0cdc7890f2e27b20cbc19705ee066a7dfcda11f7b05246bd4fbb91621faa7dcc69b0e913ede363874c9f6b1b1c380874c9f671ed44164337874e0cda449c89f11253ec636b86bd1f5a0ba43774faf8dae1b0418b86ee9f5b15ac2ed480f916a203a40bc70d0edd1ede3db881705c5223645e888c9f571aec377489d913e22727d4c69f06013e9e4f4879914693e9608083009f470b1436c870d0d4d25b64b681eb03d226da4b6c98103da25b216dc2c305b50b7e16182de9f4300a400b821d04360e2c1434a5382b61d2a3c8c79114a50a8e380876c85430a8417a82a29f3b0c7c7ce4f9f953a131454a4f9d81ea047211bc1df046d3e6e41b87d591361f527ccc47309311d4e273813685b30b0c16c474f8ea61a2c3a74f97858a1c1c19e4f958dba03d423984b09f271b5c35e8ac89f230b1419b4f8d8dae3e327becab50c562ada4b0c6c50ea125464ab8961098a25422ddc6d71ef916d636d82310ae617621ecc68b0d3a125a090c5b50d1a16ea08cc12105d604621eac3d905ce0f527c7c73b0f5614447c6c3210d7e1bca7c5c6c90b613e2618f825a838f0c6c0e3811e906b229c41a4f878632096c7c2c2f507a11bd618e86f49f0720cc458886288370f9c20d4f818dae127619086f4892b1254347849c95970b2407b8f3a84bb1d7c32d844d0a61096612c82e904b92b2619086f2958f2b245638acb09722b327bfc3230de93df619186f297433df45d08ba709722e6a7becf7d173e12ec5cc4f7d897e13145cb4ac995862b2425d8ac4958712fc2628ac29ef708cc2b585d89ef31af43764f7781fa14bc1dc84b10d3a1dba132c09104c93dd645787fc9ee70f742be803b07e53dc644d88709edf0f742c1804107e53db623a86a6900b00e412080768f671ecc4024f6b806200a47b4c61d08a53d9e02083dd07e607dc7b2c8390ff721f43fd4f6389d21a9a7b0c61d0c751ffe45887fe9ebf0a5404d4f5d81363cf679e87fe9eb713b42294f5980823d5e11e8f5580a601da7a9c617051e09927a8c6bb0de1026e046809a9e9f010411f858103e93d3618d83d6914322d4450483d915e20f27a5c7f511621eea7a4c05701353d1e048809b088609927a2c8af0f893d0e08983009e8322bc3ec4f3f8fb63cf645887c68fef229c3fb4f3b8db608b41804f3987661c3419d4f3783fa08340194f358636073c08f4f338db21954798c2330bb92ebe2f085ed175d3cbe11685d88b1317842b185889e5b072c0b24f2b81ea12c2794c5630b853c9e0fd82070065) (ReplayFast.packedGroup 6 0x171c2bb516f862e1bc28b6c02d043545ae2d690b2a2d30c5c16e516785a63fbc7a45165916a45728b1c7c710663ca28b0c17b014d457e27786a6a2bb18e48adc741216b1cbc86490b50d4d45661d7887ca0af11d482b515782e602628aac7350d4d454e39d8638a2a3002c04d514f884a16b486f4079847a043403c514d86261b3416e514b8ee61e9a82bc70520ad452602385ad0809451e7a2913ca28b1c043b951438382029a7f0c59d1fc145062b585d8a27f025c05a513d851a3d22449c79b0e990b8e44982e2a277019418051398e2a141289bc473096143de23390f6a26b091403b90e107e144ce36690169e87135c2804115822a3d0a898c4ad0201441626b9104a25f20f4418512d8b020fca895c83d05a544a6293912790f6210a892c5a90c7e1b1420251238d8a1d32890c83d0f71447e41a90faa21f443c88b511da0621d7c87a511b8f66099288cc75f0a61445e0608149025103ee07b80fb006544567a28098a2271f1c04c51118932145a887c7d921d544360eb8264a2171a842dc51098b92105a883c83109ba1eba882c53b0a01440e3d687b900ed440636485b2a1ff018c0194011851a00443e3809a80231ffc0468615051a206c0088264a1fb43841f94f5d8f7220f420548b1851a3d7445850fb807e43ca427c84f04c943e64358500909f201c42750f7809a3d7a87ac44d0cad22d60f088b4a1e712141f850f183be00ca877c59b0b5e1a9a876c4ed206143ae24683f4a1d31af42f9856b0b65439e3af87a6a1631204280505589ba3ffe060812c9ea716fc1694f2989160fc2561c4a1113522f62e48658916b16542e28576916701a405348b18c2a0a3413348af8e1a0ecc19c48ad852a3d22453c173110e229600480989147172420d489f80d2409244dc0570815222e24f840a911309f48584887811e3ffa111c6d30445220e36684988eb3132c56142638122098a134c09104d11d5e3698f288b831b4c2e045c38da6170a1f8c3dd07e109ae048826a84cf024413346e581223d4a1fac3dd07e90fbe1ee83ee87e70f741f944a58daa1292367c6cf0dc91b463688758881b1b443ab412f811e04ba093c08f024d04b6047812c8257023c095440987be1022169c3df081904a60478128813b023404e42bd857a0b4a04fc08d013d0266046809888170f7c205487d858a4152424c8ad109120964568888900f209440347d7904a1f5a3e6c8250f99206e458881a802722c400947f591621fd243bc89f1115219e45a88b290cb22d4443481f916a207a3f1c8bd0fc515a643e856890bb226c43347b1914e1ec2426c8a710c92106453884088e322bc23847af915e1eba3d6c8af0f59212e45788768d0f2294343484991461a1a2b4c8830ad111c642e8470888f213422348479096111a40dc849088d1ebe423844685c7206c17140138f5e004a3d8c7b100251eb63d68012a1cb025404981969e9311840468f48a1bf01142004fc78dae3f1a7f2c6db1fc9406e23d901a85471b641514fdf86423f7a810c3e520413ec62f98fb09f5b1b6c7d64753812a1d4a7bbc6d91eed3dfe36b8f7e9ef31b5c7bc46f58dae1bd2564c6d715913dee36d8f7a8273025409c4135812a04d209dc095027504f604a813c883f0f9c20f441787ce105a053c093014d1dae36c876a867f0b1419f433d858a0cf23b9c6d90ee51db636c876c826f025409b447f87d211fa379c6d70de51bbe36b86ee8ddb1b5c37647718db21dc2065c2c901950b7616182dc8bb71b6c2ed4f318db63cc22eec6db0bb9175e36d85d69e5f1b6c79745d98db6176220ec3e7083910661f384188aef0fac2bb43fd87ca0ff2202c3e50809100e1f2840288030f9420041e3858e078a795c6dd1e5512be36e84ae896f1b7425b44b18dba12c225ac6dd096940d61f290de8d331a6481a4f938c023e4a43dc89b10f5438e1ee810d091601d41f890e190661eea86fc047092216bc20250c989ca432286ec5930b461a9a86dc3e50876100278ec4e11e39435e02f90d6a1b316f430550d780c20c0286ac4e10a65434601b90d0a1a7043442d80750f8720943e150d1821a01d2867c71f0a0522860878553037d206602990a684430b8c34388a11031086612783008037088400d821895f72c041588afaa19b11d427950cb83160c02864c4e30d4d431e832865684a7094c18050c58f661f82417c2d101c92076171882f10391f6e45887da9f770c641e7486d9f7621b2861c6e70f5543060218251044142fe0ae8512a17b0a1c11043ff87ca0ffa85dcd991b0205146ee50b9848a01ea85bc20904b142d61f48452a1670f9402384009d7f3aec38b8ebea16309cc6e14f39858a3ce221fc03f088210fc246850507e221c6438889b106d42be2708512a15b1c2c3b750ab85ce0a7a854c7610536196a19dc2c507620cea853c10f00e94296852814302a23622852cda1029635ea851c94112ee0ab44b550a1a08614da84fc2c50675427603880b0a1370cac6cb50998dd61ea2448c8ad1121425e0a98e06a12b11cc3535093848a3d5272fce5f06563ada440c02304351f9e44087e6a1230cac6e4508f89121402846c5530a01422e1229089821e01ea843c0df210b1eec3e8c8b10fa1420e216846ca1033cd418d907f85ee0f3a83bc3e520ee144283ec491091e419283dc547178d071e07881c6a0f3)) (q (ReplayFast.packedGroup 6 0x2ed41ac8bbc97930b1416192ec97831cdc8614bbba5ea2f245dd834317814bd697a8bbd069e2eda97ac34906b62ed2079c0f301de00ca979c03b00e94bc622d809a93d3116c02689e901354bbe0ad873f0a314bb60ad83cb0e7e0e52453cf411e8a119445352eb8fbe215a974c23f05a207e2973c59121914b9602680571a4d4b8e07c8032a5c3173c20f465f8db61b6432f52df8d9a0b7a617cdbb0b063892560c7370d92146255fcd8d018230ba55ecabd25be2afc25f8ac0a5bf130c2608c28957b308c55e84cb184d4b7617286f2a5b7015c230809ea5b300fc1f852d784f609f46d752d5953e18ac54d52078d5e481a969c7b5117130b62f885e7185930be6c68de11ae630bc70e52d1889a4b3e36d86d90cad20be060882ea59b00e4965c04d00ed4b26035841aa26b00ec89a4f3f9ff23d22619c5f90de530c60608c2f828e2b1e8c988879e7e221a3accac70eb230bc26084bd186530be61884c718691d662648759098630ba86bc5f51f5930ae86b808a971f2e3c2f685f118552e3e5c985eb171d4b1e0b38532a5874b0c92a511f8a02447c437521981224862962d2bd2587214c41990faa583015c16952bf876a0a7a95ec54f08d54aee7b88506a573128426752b782ae1d4a95ac4ed02fe14ca282d05501ca0d3c282511789ba445a959c48922094ac64388504a55f119429352ad890a4aae1f888710a0109a630a8268a553014c20552a78a9e1214235901107e14a963b8876b05ce1a2c37852a38c0a2b22950c2330bb14a7e27681388e071c0c3828452a53b0714052819c87470e8c206529b802a008c10f5299851e099a94bc42b00c6228a94acf931f1a100a949c6ff065d4a4637c840ca51f0e741e1528d8d8e405a7f6cfed0a494a2e30e863ca5131c043b7504d89ae4132943c4e108a5436e02390daa50b407429883b90ed94a0e0ed822504c94a0630e8638a34318748d08452a4ff113431d527d82ae139c289527b8e761eaa93cc55d006e49c48535277806e49d622a855d24e72064938d25308d549be273813aa4db1ef4868526b80a6434288ad1150f71111e2238f7109fd49a636b8608a31f190431d8703231d499e2cf8f60a3c7102c8f184c101bd499639d851524c7113431c52618d42189a819d03301c5497e310861f24bb124492dc48f0d4d004e0eb8012a1a700dc86952598f9a216a92bc1670a69444e0609112a4ab155c23552538f86216a928c75f0a6d493e39d8510a1b716b486d524d90fa04f2925c7bb0f721fd441e81f50bc20b4a924c1d703e9491e42088549037137440d5245830e14d2404cf451011490e2b5841aa0cf0f9c8335241807643ca458c27308c222c291fc61d0cb548f63c8807aa1c700ec871523b80763ca290dc6cb243548e61f9883910761fec3e181f5001601da90ec03b2439488e3d792229e973d2c0fa523780723d7291ac4a10a4d3d3e0208f4e9ecb3d940fa5233807648c6242908d10e20fc2917c7c300ed487690e8f58a45b15ac353522b89d613a48f2522989ba4232913c05708c20262912c841108d488e435908ca4431114846521fa11a21ac4378f41106a04a400183f0a43b1eec2c1883307e5469e3e691a6a437084416d52198c2a206a8cac4312329485e3af8656a42b0a8458952138c2a09cc13252118c2a09928ccc13b233204da907c2510439482690483f0a2c700fc8b1520d801a09927afc4671ebd482e24690fb241321c47a15207860e1b3a902c2fb053d480e06091d4a40300fc87d91ff906e20ec3ea87c323f747ec06f51f5807e014c8fa51fd8a2a144c36287030d4d47ee0048074a3ab00fc8ea51f98182470a8fbc70d07661db28efc03f23bd47d685390e121f547ce273819d076204ea8f8c8670e4506ee0b383bb037547be42e8842a3db015c7a988450f9a22b28f5c473092d47a61ec8626a36305b42a091b0a3cf13c427791e58b2e16a435351e38972102a889c08f07be015c0b4801322254236242908ca3c308c42b981e2a3bf03048d651dd89422f5a8edc0fd09693e0e1f88f83099d094e1258252a1f313748e185411e8243e22d9c6c30b65476623187aea3af3dc428051d5891646b47cd83f090eb1f5c43a51d3875e0ce28e8c29905360c028e7c19103260c028e6c47b20853d0e2a08f429ebb2064029845d09423d728e5c4e10a2112a6254847ea393129c23f51c7840600ca8e2c2e70331470e0b591c189be04a28dfc06500ce0c027a9c45f1ea5432e0c690caa37b464422951bb89ba05a4094906b037146e6011821ca36f41947ad5075891241d28dac3e71ed146ce0b685472363469c8d7c1b90fde1f2a8d6c48b20e946ae0368300a34f11948d351a98182037a8d3c16d013146961d88338a347025430e8f5b23430fac8ae519f812e02da8cec2970139466e30e8f5b812a3d6a8ccc3b110f9465e1208f549e8f0a340eb8f46819b075c13781f1019a1ec27a7cf4f0ff620e4896516f8d8245ba8cac59f21bd464e232817301394646310918f8c3e1a9a8c5c2292315463636582e0a317085c10d85ab05b9462601680bd042e0b2c071518785a60a2c2de8658a30b210443751838942102a8c0c6e30a8a30d28bfc6c70c7d45f686486a70c42114a8bdc09322cb18742d09164a2f30f942295177847201da8bac485226945ce30e88bca2af11948ab517183c2) (q (ReplayFast.packedGroup 6 0xd0c9e440898eea065404489cf0e720dc640a8a49276e291437c8287050a0d041b5837103ca278c4db839f06061ad415e880d0f6a22ec45c92910cca1c8a39cc9810e72260404982b713c63f8c45f481f875e0a72044c08913c60654227881f050e0f2c1c28383122e14547df481f8112278c4c0881f117f0aac4cf481fa01e1ce615a895a8113022440f8981068a0eec1938095145e22fc7ce89370e72072c48b8391024a360239cc3270776207c4c08345011228bc45f8f9d11d207444db80d9141e1ce44b6895b099629044fd8a238d7e4a8a39cc029002e087c6d783930e724054260847314453e764db81c50382230e47480d5122d22fe044881f032a22fc0d681b5126e401c47448bf93024f1c9e54089903e260404482b312b520ae2658a40811328bc4fd80891f3a1814520481f832a0a1c0ca881f118622fc4158811064e3e8414248c386820d241a18a45136e1e6c9468a2f27ae290245fc39b064e00a400b8093050e0a1445f88c307120874158899f076e3f6a45fc775050a0a1c1c588bf136e068418183c29f430794736838b0f3626dc520830327a939b60f28a4511860e244db83030d6a0af2461c3bb072a0ae4102895a917f024c05888bf016d207e1dd81950126207c05b80b1050a1e9c45fc46d010e3e8240fc77514924f0c4618fb3117e207c1dd8e6d122e28bc3d3838f201539b60d0839b068e4a4a0cac77508a2025431c863b0e7a3e5c39d89cf032a29049e7879b13c62924517839b1cda06848058917068e4f0c45f88c3103e3ecc949d293078604941848937038a23a29e1c6ff0736024c9e1840d133e190c150500b834202547cb89cf0dfe0e6c0e581c111d224dc18485210da2230c7d983c305720d0c9e6895b040a26da0cac09508a218e439e8f97139e1cec0ca89e31cda402c48b81cb27b1402e7368095068e36040928937038a4f62736c09502c2245c1a390ba832b025422886390e7a1cec049879d145e29249ed81612016065405b8917126e24cc852852111d206ac73653db839e4f6651793d7899623a2416c30b0d560d2437e83c3105a1c8a9eac6af05794f4e18893d18d8e0b6a9e7c7a1063a3d429e6c343136e1b1c1a182e1136d4f2e0148017043e36529e4c35b139e4edc52253c79b2e09dc6d353b382b64eca9e2c6bb0dd94f0e32587830dfe0e8a9e0c3af067d3e760448a410d822b22044c4bf0996288c47480891f394efe1d7865aa77b00a400b93bba2de3e0410e53b98052005c143821ea76f02541bc8f96a51f1af42dd4827904e4a3a4eac5f90cad26a64d489c2924f05cc49349a993520d6c4ea4f759eea3d049dac26704c61114006812c91eb23d42f8891c832b02540498197089e06543ce8530a7671cfc28a53b18d9a3e629d7c3130d96082c16f53ad86fa0a1a9d5c4271145439636093aa9197068487288caa7570c5c37953a9862e1b0416d518788c2461a7e7cfcf12394e9e3b78656a74b081414053a18d9a3f0251cd3a1147213f450553a38e8e18f29d0d3a109f213ec50c53a1921a13dc490539f87ce0fa498f441181fe10447f9539d8f363d427eac31d0f3e3f529cdc6bf0b754e663b181890a694e5e1c183d4a46b135c91a539583ae1b929c9c7450d4d030e06180e902514e460348032a71f0b541278216a4db49b43e4538d877a054445052998c2e4a629c5c31f04a9033604880cc85b30c5416c538984de3ac29c3c10903714e160f18032a707112c0195115a22a01d2440c015110116d601185b50835465e01c9196a70310a49bfc0630835294e28885130d1e1a74529537d820601ea9bdc0531eaa44847a953798656052c0964179818a05e409b537780d2228a9bac24703be085a9b9c28d01354dc62d585990d4d4dbe0228402a6db0afc1d0881ca6d70e143a7489b88c2226a8c3c0571e8a20f48c3809aa6d3086c00d81e105ae1a9a8d3cac300ae469c422536789ba051409450cf82a2150426b90cea6cb00ec1f853638ab611aa9b0c43121bd4d7e21083fc913720f47a280571136026424f92c6a5074a0c3ab535d80a60b4a9adc3c126154d662cb85a926af4324288535587e221c427f535388e64d4607e84b0a69f1684320534d821e29f29a5c42107fd4d2627684a7268f032423f53458d8a125a9a1c86f106a0fba9a0c73d0c814cfe270924ea67b108c85951ab80d646aa99dc083203d4ce60c7813c977b0cac5de5337838a14ca994cb3126522cca99ac08503960462999c32b16554cc60e7932f810a0462996c4e10a614cae5958b3306862c82994c4c516694c8e5ed84c917a54c2e2af81be87a70eb41e9485790ae11aa5fad30b2646035c06a8bf4a64f01348685323a6462992992c3e708a54c8e55280db15614c86034841887a70c6c1e9531f81ea410a98ec2f705ce047a98dc86511554c66026845b24e349c403a5317802a46e298ac13b234a04da989c02d04394c462a5846aa61f0114202530d88c2226a985ca65163603645985309877a2992983c45b08d54c1611c807aa6071d1c3a285b0a6031b143a452ff89621d6297ec1df0892113c021806100654bee87792f9808e10121aec35d06c20d445f74bb5976a30b457e8343160130b65da8347069a2eda5c8cc2d172617945c852f7809a445403b52f588ae4bb62a1846aa187172432c829d00d212c420f4bb595fe) (ReplayFast.packedGroup 6 0x502e05d9427288e502ca2bc6651c1d502ea1394472816515694b944ea817509c6cf8df928163824a29c547094251460849436a817511ca138dc904e6367ca29828b28a2063c30a803f09160fc441c88370f661f541328267001a0c9ca055451a84e51446cf5453a84e367c02e80a7031e514671e8d86a89f19bc705544d9ede20e42c18041289750446e4544987120872a23d4271c19511619589c4a88712d43ac520585ee4812a20c3ab07060f3aa1fc2e9215550f61ad8306a8770314019543985860b1c10e5437807e122c7c1543580824a9aa19c2fb05d2046aa13c6751b4e509c700942d88aa50b2a18d03f1c5950be1268247060150b62ae941308d5500e250940296eb0acc1548b74a85703c4180512b800244aaa0cc16b283150a630a82772219487e24284dd028a487a791c66d0cf63c8aa13c67528435084a12c66d1c55508e1d7829ea84319d4a0fd297283b19ec712541b805a085aa0cc14320c1505e0c99415853622caa09c85310664b62a08c27b0c2a5032a07d01b006550363d987fb24920abc886540ba35a04fc94f50cf89ba433a436c1bf10da141a867c1450a01153614d8193014d06f61e0854d0379432e43590ce846f432c05282368433092410c5409818a04f2a03c14d037d50162e58236a80705ac26f8526a803053c2468f42a7ff139c09c53df811e4f7a9fed1fd08a54fee1d583cea7f3024c02e804320514fde02e80690871471e10a91c6a2db00648b653f585860b1c10f53f3a7b604ec0649190a7e3063c9f7c0a7004204f29f6c44d0c794fae36d86dd00d2107a9f4c17b0271447e246911ea7cf43ec3ec9116a7cb075c46053e38db6107a9f0c639089a1442808c45f255139b68088e6ca7bf137c3d751d989ae185c8ec53dd80a63d4a095c4df02d604aa9edc2c9058a04ea9ecc6c90931457e278915ea7af115c95353d58dc6134a9e9c6c705b94f3621e841aa79700740188216a7930b5400d42db8d960b6a9e3c68b0d3616da9e1c41f08714ef60af8390a7731b7407e8300a76f1cf494452698db649a27d0cfa103e14e961c0801aa6f31d1c0ad9068a5d31b0c2db52d989164b62460c041118146ee01e92e8a2271184889510f807e443a8d3c145237520b63c5882c985b11848d3435d86ba30b29bac45524a922c602b88b0a35b00fc8d650f9828a43e2367c03b214d0c1e18386cea62313749bc4a39827e28e294ecf7927792b0e2308ac2a2630ed494e512d808244b22b4c039225911c6035913087c70f8c2b443e187c211c2875c03f21d54b060219374a1db11849604c338d7e30ca82ac17f21d9178e0a490548447178c11152f383260edc053437f86fe4e8296fc38127a50c5618a92dea5d703d47f948b58c4622d280dc6dd20353f7e35e8fdea5270b7400d5011a0220fca948c4e702ae1452946c55d260d49b63a390f0a45f059c09e520b8d9616c27ebcfd70cad480e2b585f71e5d47e622d92a6a043169c8105183884a437a8bac42f21bd451e02992f2a20b11549ae50f189ce056428b50bb829e482a852c155066205f409a505382fe13b40aa8136a02b00243f587d101bd403e2a384a108ba149a805c5a10435401e19186f09fe30a047b04fbf88b64af27d9ce6d25d62912563c0c1052a2b1a7d0c7f710013e7624291049ecb00ec8ba4f4788ae14f42354e6d88ae4c4272ac3e920a538f60a09202949311ac461c8c310a529160a091f8948311042354a2f820e283e0a091a893f71afc37649ed8cea376a4f1c42d139f169c85949b787be135c22e87ae933f1ef442a92bc9303014c1e1496d885a167c20048578a02115c7b8885692b7041c52e4937808a10941ff4917906220ec7a287c3013623a61578076918720cc91d48c19eca0fca45cc23d04de013401c88b900ed22fe22d925491731ee47a287bb0ffe3d1a414d1470f712046917883a901f013487147b5809a49b47af478988e612ba39cc37922b11b3e9ea89ed240d17be1f3806d21e10f0e22e918286e3194c22943378d621bf43158722861b429485d430b8d5a17bc18686ce832b03f40cf40898e72024c19b89e30f1229040448a450f160c2c1b889cf07360ac44cf82a10c860654460929114920edc14e82b90452256a0cac195066e278c3c48a41011229143c5830b050e0a141b888111cd90c2e04484510c71022619b89e30f1229041858093276e273c3da808905020e2c4db87950d5e0ac44cf82291fd60a742ef83b70d9e292445488bb27850226044833713c61e2452087b5276e273c1cd830b032a025404981e5040a26dc9ea880f105222fc13f87951c7a39541e182b1034205a445c48bf832a1e24520833713c60c2c0f287b5040a26dc9ea880f10524edc4e7839b27720e3c48b879507860ac40d081a51173267c7f889368f1302248b789b70f1222e47e3838f118522e6044916f08a200a400b80930c720a1410e93bd093a0944415c46d01691e268b784510052005c1438281043a0c847a88638866f0224228882b066e29049e7831d0de21afc3c48639050d1e2650789b70706036c48b433781120cdc1c28383122e29142278a2f0a2a1e2427d8e1a866f022419b482b811245bc1be8a41066f4f6c1ea419581120d040ca89e307aa3fec19b81cf122e273c51788e9069a26dc8b7882a832b0d040ca89b7274a1ed615c895a832b)))) (q (q (ReplayFast.packedGroup 6 0x38f4a8850ff858e0b241f390feaa7f0174a8c4b37966e0d3c593553d85ca0bcc08f553b80fe0204814553989ce4f6a631c66d18c5463e8c787410c814e1603483e701264c8420d901b0b9a4e12a9bc59d22f9503e03483e701264c842da940eaa6b166c31355338f561e9c37587630601498634e9260aa6315c42ec552f8d961a9aa96c14f1bd94b9e2ce92e6aa5709d48865529a96e0fc2a93c7150f4554960c780a6aa4713b40c78532a9f353e428c53ef8b3e0ff2134c1d7285209a4145832727dd5486421887b0a49547e276818f026d4dee01c824126f548961ef84d7244a2602a8ec56d0c4d546e36382e0986b128461a551987ca011481450c5a18a3ffaa8bc96f03da260a06ec03d029a0b4406e40f581ea12d20fbc2d103ed545613b9248aa2715742159475264154466388c6f060131ee63d8c7906014ba61f5844b0c7a4ba431d550f89321d6295cce212572380aa86c7d50ff1542e18e8758aa13116422b8e20aa0f38f46d255059bc2050c6d255038c7a190430f85b69fb31a3c7ec550181e20662a7fc13d026e055419c53938e8e0f8a7d4c73f07c51cce39993928d271a4c7d454fd8d1a189aa7dc35b161d53e6273815ca9ef0c6c08d54f58d92124ca79c6a10b6d4d9e2f090ec86eb006c8b68374914b05a44529366a9e3059c88a54ef80c610a420c54ed85a22c72a75c45508d553a60648498a25f44bc96c54e7821a122c55d54e58e764f82a71d3250871413638d904ca9c3113428b50d98af24362a6fc4c9161944be8978ac2a9bb1c6c28354dba1c24902a6cc42b0831535e39486a6a9ab1d1c31f54d39e8a21449b154d18646046aa67c3ad0cb5533625c930ca9970b0c1638216a993059c91354c787e620d442a928c813b119c04e54c58276530e06486a6a983090492454bf9ea21bc435f8516a97b109c23648c38586230aa02c067280952ee2798452a973172488492c90cae3f5c258869d0edd3f4e7e98390a96f20dc3ea80e6a96b1b2c80b54b38d3a1d22883d10721f5317e62f8c5d060152c68d584ad083d4456026911486eb0dd409d54af85860b141c854ad89c2226aa55c40f0eb152a636b86d90f51529e8af813ca94b1f244208ac2a94721f445787a6a9430ba408e43e389ce056428a41dd83ba0f8a8c4c0192311222e41e888b1e3940ce00681d3206544760c3911ca93f0cac7ba53f189da4fc29ffc15727fd52561e5815503a151e61c281d0819f033c03a5471848a4dea789c6650cde3c4aa26c3c1037d50de1f581e10065502e6618cc504a54f9e273813ca7bf1b0c2dc42d585aa0c92887c15b0a3123a606b807a91870c441804613a5a240e22d2c4dd221d04a609488c328ae3832094c1291186502c7068d8702f602a469485a51c0e4904418883d0ce6384482a8e09130237e403486128b4b05ec0548d29291600843094463890a4ac492041299186502c70685a5006a118c6da8043025234a491d88390f66438c00580531bf251e44594613a47620e43d980a7051652546e4446391d23dba094c1871c12137c0c08167002a0fb41ee80431a5248ec06093e71062381c7a0883d025226040a38df91bb650dca388e0f0c26118c9ef54379c12127c258943708e615149778e10a89720c496c4bf5821a052406f45a591863834a2b88c31c1a1694a268db491d3160ca2588388b4b230ca058bf5015234a401d8e0d0b4a381c920883b0f86527c14580a7009623a2a4fce07248238346e488390f66525613992110016438a2d2c0a91a5252542d246e989c2416a2d2c0a91a5237243378e0b192232341f68093014e0a2c14c829b29420f9ca38949f0b9222d427084ad094e14d43b286a70b4a1ba2a50c0a91a5251dc6fc549fa03600cc0e99213100220d491d4bf59186502c05480a1038a07240e08187030238346e482731a5200ec1f6848b021a48ec06090e3107220dc41d800b00a61ecc3ea87c31bf24844071807b28e20b2c15684b108e62fd2a4ec32b2531526e0c380a6a93319543045437821a50daa4bc459254d525602590e2a92743ec438948789ba12340a48500a863491c1e154178dba1b6429b484f851e185c0eb884ea7cb160413793e4a133061c81f48c3a816521c461845908aa115c33a807107da32946518e2b1c02387c0349471030e505c25688b305320c0433e867b1c5a38943af902b2131292633e8e2c918719d446146e98602086437486089187521ca0588c31c3e150c52448c380764a9c70b8187118619b49b19430a92316f488e5431a86238aaa43d487291f19d4698548d8f3a0a8aa45c17b256d0e661428398a9130ea41e854878152502a97ad41325e952161d4829ea0d720f44c0486d8e3e21b2095c143025641aca0c51c38fb6470aa41c143036d5206309845f0f5d51fe2458a0ea3ff00ec08390fb091a053c8ff547d894227daa3dc3bd280f0424a0354798516484c6e4547780a6438aa3ac49f28a14aee87d848d029e4aec41b54738e1e0cf2a38c419083e172421e52738aba00ec22a9272a8df175420f412b865604aaa36c85310664d9442a87bd10a220f422a92a9097a451aa35c833248151a601d946788aa4a9aa32c73f20d1518e0f08576a3b302448ec54618656050c593545f829a5176871800923a9516e41c87b322195166052865ca88f1d943895427805a087a067c0cf0f59) (ReplayFast.packedGroup 6 0x37b2ab0c6a5208530fe3ca8c3eaabf1dec3c18777183530fe3c78c3e985f0bcc35284b08afb30bc2be85811b792026146880926e54e1e2a39386a363053c8d8555d8fba1f4c8d6555b80a62604aaac8450f864342328c651046654c28dcd183084a018c92191b8a86350c423551278786449c80752478a8611ac9238ac2aaa71cec28a5551825202d2aa7c62100c624dc6638473083155060b2929eaa7313b404a9324a9433d147af544da4be45e2a20c34f060d450600a806d2282100295bc17f256d50f635f86f2a7cb063c29a522d89d213ac226875f251618ec32b8735245941f683e8c58a7231cf494551b9a306440449b51298fde2282887c05d014d15ce11885730bb544260b49226909f09bc42750c388ca1284894930c9feb1afc8f54d0d8f1650f266ac6a50d22124a5dac5ad22e92c9e24584891d750d765da835d164e2c641a28b1a964f0d5c1a58b26964333545904c399a1a3fd460a878318713fd63c08799183934363ca87930ef6306267ecc930a76325a66ecddd0292360266ac34b06c22caa666c61f0aed332e17d94a0998f47948c14c6389c244647fa903e98b30f949434b959b4a053c70a4b93808646e40454b7f892a2c125bcc73b25152dde2ac944c93e711ec07c80ca93231afc378441180d2106a005c00b0822320a451c4ed058a0b24aaa400b994610444c8800b0cfa19b433d8c43193a168401d8ca7195618748a98c93254e1154aa746a389321442005c9f30d460b94178825508d219f4336800b087a329c8618caa801719ec336867d0d4a0bcc64e800b199a332c30e91090b92485c258400b8cda00ec11e8b770af20fcc41d87c300ee002c02588c1114609bc66a4b77858a2de41618b77117a1a4417286a50c1e182c37885c916fe33745e484931a1a12145c44b7f86860d3c5bf87a117291a8e17282f104aa11a435186910d4a0bcc21b904318b216dc3798b8f198e33f411e845528da2e2c5c984bf08d5316617282f104aa321c62c8c5f821a451a62cc03b0f761ee4419883d07e643648824c4d8e8e443a4f9cc4d18c619f433d804118ca317c62b84550c3a11a434886a5093210dc953848b25ea31644fa89f3250e316a62fc2e505e60bbc1788c5f218718748614c49847e4f925d8c093058e0b241f393909323328c4c88017006a00745d88c48a41f055ca9c4c4998d2116c95392f51892324c64b8c7b8c3a4a1a624c66d194d2ec605488bc932322f44c880a918d1264604b8ca305e20bbc17282f317620a746248c7718f609bc0eb89911e9e32724c8c28d288210ac4c890fe98930b0c8608c489763328c5d88c49058e0b0c2d0920ea883321c8b18f4897630bc404b82ef053a0a0417882ef05ca0bcca888bb1051a31ea5d8c96b12d22ec2208c411194527a601b810d13d132c616282c92a8110462088cb11967025caa94c7d85e20b9412d8c7c99634654624c67b193910462088cb3288231248ca8cb0a88301c4aa94411a8821044651506baa7e54ea63ec2c7058616b410e441198fa0f9416382c9012600cc034804b258622f434886a51886321c63b914922d6104424b90d11e3a1ee48358c9698fb0f9416382c9012600cc034804b258622f417882ef05ca0bcc6218c8718f600e411e83df0122075c13780770f761fd40f882f105de0b9417982d118fa55446378c7b2ab3030400955578b3e108c200555582fe04f2aa9c46901695106a2080451885554616282c902f655060aa8134aa7f1cf414054419946011c63b9441008a0bc4172866d194e095411e953f18ee0b0c1408c7d05a22da2a9fc61d0cf619f464e8cab0e7a54eaa20c2f105de0b94179826f18f522f623488bd1a2a04a433a8cef01764b0e049953ea007011c10e4d1588d202da687c7730f4534068ca80ba99ef110484648bd99ee400c639867d0cda19ec6558ca7193a1cf430e88bd2a76321c641845528824b0c6494cf78cf6327480182f105de0a7c30e867d0cf63404aa08cf70e7a54ec6414cf79a2a343c67b87472a75550633e8cab05e20bbc14f8d0119265106801873d0c3a31cc17293a30c7209fc2bc8c77008239b464b875f207e41a4a2087a69a0319ec33e82f120060bbc14f861d1a02550442988331956327439e953b21f6320a680c67b0cfa0bc4177829f08d211546808c9d05e20bbc14f861d2a9f321c861c2f105de1a9417990c29a03345468092970175550692a8c72aa77167c31c480990120aea801cc7d20060a0417782e5079e11a482380b718e60ef416382c50586010c9fc89ad138a0d3c4f78637043a021c4ec5429809a4dca801d00318f9430e2e492172185400e2348c7328520bbc17283cf077a400c4bb80bb2a762f0aa14d4292a230bc417782e505e631ec1388c7ca85309b417882ef05ca0bcc63d826f18ee550464182ef05ca0bcc178942918e6553c64981592a21553eaa08c83285204fc639954d8aae00fc961848d2a9711049555541808e09fcaa050c184fe1684860554988aa4b0a5d8d53b1761551e31b85b8a8530bbc17282c505860e441cb873d07ad3cf679e9428999329dc1578a8c94cb29940d581a31665299655981a714c93186630823d199132c633d8cb0917f01c405941f7807a07da452c8a510a222faaa2c851251922967a28f411149550e8c3944aaa830b1c16185ad043d4fbe21193eeaa23)) (q (ReplayFast.packedGroup 6 0x41c55755fb810e096aafcc0432871528602b94a0970b0f045c255f7808e50e2afac7ff221957ce09492c319c557c6617841eabdf32bc1468cd29e7b0a3479e913cabdb14bc1dc80fd0ede1a7425b51bd8b5246f2af5c529215957a61fb8494abcf2cfc2f88aecabcb09cc6e24b5387d20f9428a849a96972d4c5a58b4896a71e4c3c68b52abc71c4c72a5503aa060482af0c2f507ad577e3bb8b54abbb0eb43b755db875a1e7c1eb54b7807e43ac24694b6aa5b54b46cd55d9975236240a08da0ab7b1c2c7b14fbd9b0605246f64bed8d2e125a5f5c0ab02512ea60a78fbc973b09ecaec44fd825202da27dc4fb17da13e45f544fb89fa13ec5f44aef973a56f427d84f715dd2e765ce8ba909f22be2aecc2731b5956f6ade8af0a70711449c155d7889e112401955d589ce138c06555d39b1a38540a28da4aba3052470d55cf9b6e09bc6e555cd84de373aae5c14f1b295726225863eab8f243c48a84c5123d242e484890b006557162d086088747192c1d155c38106047a2f4c5e9167d57066f182711ba156fe2738510a04f150c81355bd973213f45d455b9ab722472a37c06d28dd56ee3c38b5696971e1c5a555b9921a131448955b7921a247425d8910822f073c0428116aa0b11242894cdd8d824a4c9d44bad975a33729f3d5051b193afe36b86d90f451c6e2d0860e8e331c6475f8de28e331c6c38c8ed496af2d4c3bd8b5696972d4c3c98b4a96a317bc2ec4af596a217c42f28af496a32bdc2f38b50967b14dc56d8dde8bd32bb42f48b3c9f974be421c4c3d810a3cd25d5c5790bd62eaa5d7c16527ce05725d6c1471f952eae4b185ed14852d1e5d58baf175a30f25a2c4fd09f62832570c3a706712b6e56d8ae1168a148c5a64ae18a42147c5a34adb95ba2b6c28e8ae0ab6b103c821422ba38e0b6a113c22b044d4afe11492beab673e748c2d18507852fd601b848917e956c687083f4a70f3d043f49386a18705b42a084d7218556be3128452a58f01048fc501582da46cc80a9386813302347a287af0132135496355ad88c24c34abf849f089a4462ad5d4ad0f7156a67eb9288a2cf015c2309166ab4f1bb47bc86bb0c71569622d8831106a3d1441e8855244e4c3428f846a8e4b08143924227844e00ca2b7c56f0065568e8ed901b095e11e409e55a18e121daaaa5c4852a964a9aacfc4a10a8a1332a6bc3dd23b1500e11482a49ed3024c7b44d498ec60ed429a46af8d5e481c8f888aa83f307e48c887350b3a19020fcc63b0c7a16742c894d683e707e400281f29a87500c6a48d42a80708fc11e8d588aff160c2bf8ed2a387151c43cc4df02d61174a01912710f200248e154c18ade078a5fecbfd0686305aa5dc6a10d3613ca9a1c31d0de5489601c94c08a0f12149a18506982711749124c118062078c350869b0aea52ea606cc13181a12e46084bad8bce2eb2731c16d02d2398a5d5c5f10bca17ac5d5559d8bf63f9220ad01b0066105407f84b4ab3701c408f4eb99bce39941958eb8ab330bd41738254a37b0f9491591bc914b116c452558ba45654063199178a92718748bc54818cb6195c11985daa4e34c74a8050cb89ae520486551e38182137401b958aa28b04740e84e6b80a649c2728d06518b13436226918698771b147cc4bf38182051c06f4bef8182478ca494bd98212283a5b2c29b014d2d8e23b8475027525a696587bb106615a2393c1ed1a191c9618993d08d031c94340872686cf39ac1958e5086c70b0c189830086c30edc8a243538f0630ea1a8c35106960d8c1b08b2c86a30d4458c836717e50d461a983511649250e1b1835317dd24fe49f82b50556250a49fc93f055e25a25b0cb6117ae2d8c2918bdc96c32f645b0851d16c92f6628f852117b1565e1a2835f06ae2fcaacac2e905f6047a881c3df00a6440aac9c069293602ea7abc0391ead5646022842500c6022a69fcd3f280b08f46a4c2451b7534fe6a4823f1a7d31f60238c7ca5d30f94974424984925012789c6751e253c8e33a8f22905b0e6c416539584de4e52666c5991999077630c81dc8dd30624374513181e244c28e6c0f9239934260058d089f1f52a47c751fb806e47ea9b4d43926d147f622691fc802309cc008558f8e12114aac6c10909a5562e244908f10ea2fd2847c54f211d44ce02285a704a2100c00d9133205d56263648496a63300dc2a7810d26314bb642892ecab0f1ee4868558582e6137c2a190c2a81b09bca065583915e14daa66c83d2999033e429885110aa20cc3de936507e601dc0f380cea827504c94655818a3e377aabfc0570ebe459e32d8657051616f48b3557d8ebe43d488c524788b6491aabdc45d00a650c62a19430a9030f7ca404079807201e2a9bc5912a6d21c61f988710a0533360f085cf19994b3611e92cc9e9700e47a592caaaf33d643dd87b90f7a20cc41e885507e255de95484b908d555d681280152aad49c622a9270aae73f5c14e55718cae3f5c85654dba9b63d6287bd0f728d61f1a408c811248155be1e08de6a6171a843468496905355549ee47538782043c98540c590524342035c06b018a106407e8752aadb105c96491369dd30b9c14e4ee59dca3b8433c8ee89dcb19cc3378ee4aad73d247f7cfef261955a63aa8524a893512410d5567876e1db27dcc6c31f7216e2ab2c4850aa22f4aab1c48b0912) (q (ReplayFast.packedGroup 6 0x319401a87a10d8618dc31885a10b5a10fc2958017003a114c5a6872926e211d49988758806b15e436186370c6216842d686690a56005c00e8453169a135463287290e7a085401a871529524dc45ee8c5108ea058c7cb825e9a27013489a4b2196422c22683cc650e521cf4334801d002e16b42d086310e2a15e464e8e15194237c46f09371091a054c5e684d716aa3872632c669006a16b42d0871518ca327470a8ca11be238a42468d0717ba3872632c67918c9341e26b853f26a9319633480350b5a1c546558df7195a386c2468bdd1c46135c29d935498a31c14b204c21827e2eb4277919894833e7c0a6943a905759cc7d68656887f1684415843f08da382a21fc82b0cd200d42d685a10af218a40058a41087e38546f894971c4d290638a8e151be2387424690eb0a7a290221fc43f0c62308432b4bfb88ba4d725e6d2b121d521de3d0960c905719a421f8215008616b42d086310c6e125441595a7279e21dc39e867b08da376c5e68bfb09123b2a5fdc48518a12f365e68bfb06ae301a628d4e71aa120ae2d68669092a0834ab1882a98431b6c5eec01d002e18c4229870317b713a49b84bbd89d64dc2415cb890be23082334c669177a010c4154bd197a22f743bd8bda989f3acc7204669977a11b439d85a11ef22ef4397820d003a005c2cc86310d86114c5ef966521921b6c5c8866897bf18a4b5046699a0e345c3348d12977b1b0c31b86310b4216b400b8043177a00542cc94e3169a432436d93c297a31e043c98bde977b1cec3a382c505ca0bbc5e8969b2a220f446288c65189e312c1df8bbc97a3139ca71443f8b5a168431b86c3087e14ae021969b188510fe38086d9042a007401a80170b3216b42d086310c6e1b0c2bc93712d3a114c26a8b4d09de11d421f90ad2c16432440b82e70e9a3f741c8815f03961d6221fc7150e7a1cec3ce81631e72097e1ae8ddf1bae2eb41ee8ddd1b02370c21f852b011e178c88385a5091a097c28f8bd0ad43002c646569f8f363f7417382a2ad3b1b64ade8452ad3701c417282f104b63274122969b2a221cf433c8caaad37320c35286670cf2329c6558b790936324c2468b6e969b1b743828b4cad33524c2005697810618322b7c3eb0add5a3e1c7968e940302242f58a00ad2b018c11a85daad27119426b8010ad231c0435d879b0e955a3e287912283870eac0e183ce8d031e34340568d87525a2e0e7904e9f3f50ec0a98da097ab3e7c26384cb17a95a261398d96a87736640a78ddc80bf025402f943aa7cb13b49f2564788ea124a409c6c92c8d162615e88130b111a0627b8680ad0f18a414240f1863e03c2b42c0a505395a0e2878960ad030e2c392567f8bd607bc18355c386220df41e740f181e20714ae151aba356107a8dfd1bf014d59f646484c7121d59ee06d80d711ad246647b88ff03da2462555cd9b0282360a554caab097e2aa2b3cc31d0de13d360e78f4cacef0c441be83d0aceb1b6c1198300a7f740149fd56738cae08cc32d56718b5a18eab37c5730bb60fac019566d8c3a195aa6ec55929b915fe76a857f1d3d1a0e39486388b1f09bc6e2458b8b161a0c2c7566b80824922759c28d052a3aca5cecb9d1ba209bc6de5669869e2bf2b33c04507fd599630e92cf1caa43247b45663890a4d52b30c27f0c81597e0c381d0a4cb4994aa95243926e123c248918300c61094022844f09ca594c87f92430d4d59767bc89fb0809596e1e590e6acb30114218936107fe164c2d1848f21921ccc28a5265a5ce4992acfc6e32b3d595e210846cacab123c9fed0c927f9594e36e86db082d594687090b8ac9f096453e564d8cea002ab25c4e309ca43741fe8491089a43242e385770046106ab24d0c9091e41948bc419d85d60b9c0ce564787ee3e62b22c63108a554de271844f2a6d524e9159492ac8713846318510ac8313bc9b8563f86220c6410e563da6a218f2ae4d35104fe5722b1dc9232c7318ac48c56378d8a124ab1ac7290e6a3952b19c49d13b158c61088638a6a31cc43a18e54a47300ec91c503b847a00e496545058182137424690fb106220dc7a087d51ee21412438c7032075208617a82e704b514ae31e863b0e2a15e443843a18a564d42197c3a1065e05d43f38820ac5f0cfc1ca562d8c3a569ab15c4e12765290641b88351ee2215452084fea4eb00e493a562989da04da42bc53d09ae215a686c8311a1a1f6248bc04d08b600ec48b5627863208a412a47d9913620c22f1c5e30fb243aab12c6a70192529a937c15924dd588e253841e96ab13a42294b4d88f24dc23bfc77f16aa1e145a4477f8efe1e5c5a65621884245aab0fc06d0baa106ab0ec6c52c3711d424b52cb809a4b2c3e28f5eaadb1724ab656198862273ab0bc50b0a1e41da4b4c24112d158562168400ac2750dc3535611876e1c0494482a30e9a31ec3a5560f8f364a22b06c31d0ddd582e1d690aca8570ed4a154cdd8d6a0d6c15e4317862e3372803c6bf200d089e0228227205d58261c68fb6a2d31b048b452e38d820c5c16f40ff81fe4b8a43bcf7f0b761aec3d3481390ee204a94cc2712531581e214846c88b3116c22c8d76a34f03048d356058916284299cc2c5059213b499c560381822fd2893c4d7224d58063dd90d0983f557c61f8c1eabff1a4496e4cbb84e632ea9e6c069279957f60c3903c955f) (ReplayFast.packedGroup 6 0x373a0ddcdf121d620dc7b894870b4a05243ea848d0182037c0d58da509ba2f3438a80e50596178c1938393079615447144127a72a389a061cdf1194232740618e1d09da049c0c781bb03b615e487588390f6601546dd861d1c4e097e9ca8dce83b713b404a963d08a506ee04a863308a600bc09b83770279049e70e857921d620c47a28d73024e18cca9c8dcf227a37fa093cd7309da025402a8dbb194232742bc812726a25912093d0eb1b9e075c41c87b3024e0c9c146826f04c5049e27690eb106e1fbc3ea84f5175e36945ca8109235a154ca5b80bd059604f40dd8392818715e46f880551b9e43ac41888371ee250046d2848d018620e43fd8dbb00820f748ec8e2725ea382c945826d013b4924a0280af1a5d01562bc85a10b5a16ac2cc8c9d1be23284093825f26e2015470e809d1c2a43ac26b8831106e212c7b894011b4a12547ce853b027e05246c6821509de04dc23f816702f6127c9578d728187135c38a873d09fe14fc714409d8b5a049c2cc85a1260632842d58c9d2192015470e809d1b1a03046f88515027e056c1d78da4813b4e4c09340558b42049c0618d8d00aa4e4c70a40558b42030c6c68127194215e42d685ab0b32097c10a90531b4a327472a937100aa076c6e78df121d6053c41b8f7119ee37c487588311e8a02746f890eb106220f427a809509d2063c18241db9b9e0cc404a832709d237c40b394ff2c52369409f81591c2a43ac4188837107a3dc48468441088a076c6b98305887e02ac5aa8d2f113637fc029840b093e0af624a847e83b737c487588311e8a20e43d9828d22a209aa061c055064e049c2d085ad1be215e43b385e31b4a4de470a40558a36049c1a085ad0b4237c401f83dd193e326c0f285791b9e02442ac8d8d01821d9c6d293791c2a123487585e30b4a13740a48831106e0cb45e68f410faa037c07280c3060a1ad415e880d0fc61edc0bb805503b61eb244dc4a720391d9e2d085ad1c7a37c22acc5a11b9e328464e85790b5a16ac2cc812704be4dc42748e551be2085409d94a702b2059c0c78e1521d620c47a2809d813a466c713409d9ae60a5c04e425f84fe37c401f8ca1193a18843988dcf04be226c70a848d21d620c441b8f450faa3dc455f8e1d09d61c4c3ae87650ece38a45a68d8d175e36945ca85590a0211045ee94a72812006401680bd01be039408382cb1a5e50bc10b4bdd9c4e059c0c7919d1ae52ebe0aa817f253d2d362a89486957f535c9458e2691371884334c27f2745097e6f883270e220ccc6c685e31c2a097ca8343afaaba291212fc15b157d049e2d08ca10b5a37c464e85ab0af2378412f81271c2a43ac418883d1136363404a83af0d3a18842788b4d115e373c3348e1d29ae389c833882a8cd305fc9f285371ae6127ca9c8668969b16842bc85ad1be237840938e15113636341d784f10c42025412f8ca1193a16642d58b4d1c3a05fc82f94a6969b16846e785790b5a37c46f081271c2a226c6c683af09e2188487588371ee220c40a994d7209a2d347138e290c6e0ece3ad8712875f16842bc85ad1be237840938e15113636346508c9d26e213bc2d08ca10af216b46f88de1024e385444d8d8d042a43ac41c87b304be16642d586a31b9e328464e81c129fe529c1d783b3064e48fc94c8e269137226c2f14b4d82a6123426b8bcd0e2a18f2093c25f0b4232842d68c9d0b3216ac864812702ae1a8c55fc69d0e5e4442351c215262919a69868dfe824f049c397869d0b4232842cc85ab193a43242d686a2824f16846f08d8d1136051c65085990b563274864825f0b5a39549b88dcf067a049c5a686690c3a18c471380ad0a2a14440e0828f08e614cc55f4b4d8b4232842cc85ab193a43242d68df1007e15e413686370a2202b42408d73051a3dd441883f48cd3114c1388970824f327465080c1219219a44188f411ffe049c26f81671c3a382c6f8848b169a3e642994b4da67e300c2ad8e2891370cac6e74669a5b237c2295ce3d1b19097e2d0825f0c6237846d285990b5614ac70a872f1bc236940a68ca1193a42d404a8dcf1b1a057419e832b120114ae38a85a1029a32842d68df1193a15e424690eb179a20dc26a84dd1ee23634a6e80951c5258d4b22425f8b4237846d2814d0b5a37c42cc85ab0af2097c705852b0cd2385424690eb0aae10fc41b844123ad19a67058df11b4a00fc6508c9d1cda387486485110cd21452295c5a11c1616b46d28df1007e15e4a638d72887f382c9628df084bf16846f08da5029a16b46f8803f0af210fc70a90eb106220dc7b894011c3a14148ff8d8d1a5e13b4055960704bd10fe2d08ca10b3216ac64e90c91b4a16b46f8803f0af2144428a815d012a10fc3348d730a5637fc1f391b522fa389c23984672c0e14cc697810929e119a60ae80952a464f940c784731f4645f40178bae8a57328464e90c90a2a057428884811be200fc7cc84990a660fa41fa8167233620c46e78e271e8a0a5c96d443f8b4232842cc85ab193a43242888de11b4a053470e84810b5a16ac7cc81090a8e16842d68df1007e15e41fa883710761f5442e87c3099e12846ff94ef23f634ba12fcd73113637fa10ac2c901924dc2106c2e905ba4b0201ac66918ca1cf401a820d039a0592106cc65006a1e84683873d0cd2083410a86db192a31fc0a98af4842b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5471cc799146d1f8e3f1831f129a01dc9818fdd13d50c7e3f1831f00ee38e43f18ee300ed3ace1dc82a29c733e7422586010c71313e6278eb3051e38e27eec3211ea133463ca89868fc70c7c7ee87e300ee112c31c860120991f8e7ee8319063e01dc3f183d1070e0e041c2913508960f9431d85a10c0617dc668935105e2333c65f825504de5a5c67b4cd187ca1b646608cd104de3ff289ac44b0c0218ea3f1c44b07d600ac17c82ef07560e9c8ad9351279e0f540178449027a07345d687e32b8d3f7689a89671fba01dc3bd93cf12c547be0058ce2a26b44d47ee83e5003a1b641d683d126a20e1466794cb197e09bc4a0513580ee0c744b1879312b13f7603b89650f1a256218fc0771fba0c7c89a831d06324a644b2513580ee3e7489a8ee3929a1e3c4b2431f9fba47bc8a883e519d633b403b844b07d600ac8ad93511d7a0efc3358ee30cae1c047db912325b625344d689db063e036446d52db86320c6c4a2895301b2233a846c0d912a53f768f78fdd21193abe75e82711d5d3f7603b915107ca33ac67693511d7a0efc7ee92db262b27ac981c79313c14b6e8a883e500ee112ca448659258b19ac771508d80ee423482652af8392029a8f7c3eb07ce3f942ed82e923de259403b908d25331e1c4b151ef8b7a45441f28ceb19da01dc9a891d71d7a0efc8d051d787d60f9c36d85db26a23e161748f84a3430fac1f389e71fca25328ceca4d0bd628fa8a8c67900ed44d6190908ca2231b643808e5499bb0c0c66e44f789ee2452883cdd704f236c2670c3e507ce33842df8cf4a2071af42db50b59fbe085a846c44b1fba1bbc35e8638a0cf01dc7db93a9205941368268a370f0e28ea82fc9230f0e247a826c78d0f262952816c7011f3d40764da878513813ff64c5877b130d3e7e7cf8fb58f061e5452b4f9f93e21dec4f54f9d9eea27bc3c389ea9eeb1e543c78a549e7309c46ea4c9b940612fc4fb47b791ba132c50140778f6e386c03b8dab0aa6326c2428a0d0f6e226a64fcdab2a9238423dbc7b7193e05646c980771b5638f464d4c9f8f6e0fac1f48cad19561ccc22485148357521c50781ab222d24b664f8935036a24b2171c2e30b853c967f086389e2f17942f389628f6f3c5c3db8de700ee0f546d583bd1e4a02c469a805307ca37dc01d80771b5611241f483e7021e3d7436788db1c461efc98f95230fde14cc6c9816729053c9603b8dab077a02ac6bc8f25010a10cc4f088db1c5247b4265866f1c5e27acb168e2c9e4b01dc6d583bd13b13c5e1f38e049dbf08b42ee4ecb8d8e08723dbc0771b56379c1ea83bd13b202ec042810911b51c964e289070f6e0d3439289ac9d4b18ac4f24e6d8d9a0b826a2c23f1a8939064ae85f1148535466a88977069626b26a8c345068625ba64fc1ab03522782632c6db05f20bf436c902c83cf0ad44bb407783ce326c6328d790252112c708867b1c52327c2d08639195632b4ae4801d006201dc11c821d00560fac8ae8fb70e0e1c04363821b1baa379c017866d057238bc32d80a50536529cb3b94451b2501de0f38c9b07ce31946bc8e051c2202a469a80530076115403b87bb0f721ef4419883d10aa55dc9b24c9f99360f9c0f38c651af202a469a803b025238146568cab089637047ac87bb1066327c1f94d4f8cf619bc78b4c6598ca079c683c67b1c21319664d84490056341c6a78cab195a38bc6328d511b82010433a83f31c5a15e48d091f91c3535461f38e051a0e38bc714809703ce02d46568cab1a9e09446a886751c5935462258031003a00ac02a95c922ca08748b38fb50c71353e0f38e109a0f079c3368e1099ef234447d80d512dd327e2bc863b0c724d441404c9b87ca37da632c3e71c0a1124ad287d91c45314611e910298070f9c1f28434969b19ec3368f2483cf079c05783e5006200741f38b4d18a227d459b843922de12742ff89b112a608746018a1098a30f9c1f28b4d015e353c5ee843918a204341f28031003a239c26288f122de12742ff88d7043a233c60188ea98a30f9405783e7169a3b245ee843908920fa498f8c5109424cdc76f4c5187ca00c400e8a21098a28a48b7849d0bfe26cc10e8955144a300e0f68ea497bb27e425c84c713ee4e7c46e4b4d89162d325d7c4c709922e9a5a6c3e5015e0f9c0f389f5087200c400e8b37093a45bc2ff89531362087450881ed1b812cb60a38b2c83cf1f8c1f28df7015e34d401d83e71c0a014c24083db006200741f4813f1136055c6c98499011e030408680df0d921b343e787d50f5a20dc3df83f51eaa08e40f3821d1b812cde5068abf142d2cb601f8504957f0fa41f384cb097e238498f8a0891370f9424a480d894214ec51047e388920f941f4849509321b1428a47b7920e27141aa89ee841f024c27595ae83ff07fc10780328ecf0bac7fe45a580c653622accc2d1bf510fe14b8dca88173cf46e543afa3de133a196cd870292381a182cb3706860d6c59642cb95fa53ec58041db8cca3892089c2c9004e044c02283e521be0ffc0ed849108ee13848bc80cb206e15b40ab93fc83b7011486f83ff0d9211dc24b41bb85e60b9408e40c3812a139c8da409d80aa37c42bc90eb106e3dc40618d8d290e02742a78e0a813b37c487588371ee2521c2d281491b7601043ea848d0182037c0d58da510721fec0dd826d013a) (ReplayFast.packedGroup 6 0x88c03b874f07d60f944bb93df14621e5c521497794961e64518474f83d601dc3a7878f148d1d3e03b822303d6292c7ba41eb863e088c03b83eb07ca1d3c0f585b902421b0c96d41eb863e27943a7857f17560c7c111807707ca26944f78f9d0c563a8c7cf894d03da07ac4d6900b12ed3e7e18f9632934b0fac1f283e913c21e043c989f113d61b64b488c830e651d3e5d58031003a1d3c4d28f9f071a0e3c10f49a5934a3e7e18f874f00ee3e747cf916f21193e7e018801d2775269618f822300ee27843c0879313e25a444f5474f863e088c03b874f134a1b0c3a589e10e0233463c089f08e9f2eac3a7838f134b0c7c111807707ca4b6c772474f863e088c6a589768aff2eac18f822300ee00c400e89a50afe27bc3a7838d071e334410b821f0d863f7c8164cd1863e15fc4f782230e9e0e3c4bb838d135a0f947dc89e503de419a2bfc31f044601dc1f2910719a204844f2857f0e2e3b842f085ed234133461f280770446441c6688719063e3e7c52589e523ae25340f681eb22a1475e30289d89f3f01dc38a8f9ea2a325dc1c489aca20f01dc38a831f1f3a1c548b7831f04460f94772908d80ee00c400e92db13b2417e302821c934b01dc3c789a499a33a8c38b8e9e934b2eac18f822300ee00c400e89a520be1d3c1c6838f19a2087c361902da05a1d22668c2230e9e0e3c03b8cd107ca419c13d9388a0cf0f946d8505f934a01dc7cfc31f1f393b3e36585b8934b2eac4d28ecf1f863e7c805c38927513e7e7e18f9f137e088c5258a4707ca25940f68e9f2016401c2448a1aa0170f941f4900b0d7e124a805c8f301b2286a525c3eb07ca292a7e1c22307d60f947e186bd253216c27e1c031003a45bc10e8f9f893a2812767c9a5056e2622525c6bd0b71269603b87831756088c3a7838d071e00c400e86bb1d96087c3a4870107ca262c4e08a4b0c5a2692765c3eb07ca16c42dc860127953abe3cc807699ef1e5403b4bab863e241c03b87991229263635f8498863f0c7c0e6898d044611241f283e917561d3c2c58512975700bc224831f039204dc67b8076931b0c7c111807708922eac1be8383070a073c82685151cee2634757967b14353abe1f28b450ce63b5273bc4490d7e2d4a67bc44907ca14547de89230f1a24525d5c31f039a2eac111807708920f940178e7706de04ec62a88fb1f7a144c442900719ed39de11180771a962624720c78d12fd352e1f28c549757088c1f2838117563156af28df2975701dc8b78baa98a700c400e86c31d9526f61d494ce934b07bc75149838c56260a18fc22300ee11241f2802f07aa0c7c9cb836b070a04ec4d283d7063a417c3398e77028239624d2c44b07ca00941d483ad0756196c0538c4f134e1ddc4d2431f844601dc22583eb07ca00941f3831f07ae0bd41d483ad0756196c0538c4f0bba269c4d086470ce63b9a18fc3d5063e088c018801d05da0b949c78c53173a26f2629c3d5003a0c7c018938f063a088c03b8b9d175726243c38986937b0fac1f283e9070e1ccca9688fa932b0ea414e48d59756390216bc3eb07ca00c400e81210b620b5c10b458b8d8a126218fc3e51dca088e03b83e522a2162c46a8223063e0ea48a8858b00ee26541ea8f85015a0a724cac3e519d633b49a88994863f45441f2858b19d633b4111831f07aa4d4403b899598aa413218fc3e522a2162c03b831f11ab19f4767431fa2a20c7c111858b11aa0f94675844b07d60f9c05786591a96475c2ed94050c7a09fc7c248d58b16454403b83e52589162e111844b0b1618e42ce967911a92636b3e891491ab162c3f1d04d00ed162e2c587e3063e01dc15a8885930e1e4c4bf47e38896162c31d831f04722214111801d004a0f9c18e8fb10bfe0ad415787e312d63f5ca448f4d0116314a3f1c223063a1b5c18f807707ca0ad4157866b12d633cc9a894888b17088c9e78223070a3e1418f82390c6e49a403b844b07d600c400e802b07ce18242c585dd247e0ea4a44967705ca58fc8ad88d50fc6292c3bd8a428fc70f941f481ed1d3e1224b1b87e291ab26f43bd89c08fc7285c3bd8a1c8b170c7c11c863724d2088c1c2844b07d600ac1f383ad0e023cccb3b83d105ca0c6c8ad9123055e263446a80d91329088e846831f047201dc1f282230b163abc3f18f9f0db23e74157866b26a218dc4c7949919e51f8e36b82230b1609fc846831f0c520f94157898f1f864d4462982ef05e21f8c8f74fc3a11a3abc03b844b25b618e2757c22322a201dc1f28ced19d64d4462a8f9c8b1742340f3831e8447423418f823907ca088c4bb858b220e2216018801d2015162e846822312ee45441f28eae84470a041118fc3089658c2111cfc3211a0c7c8a8862900ee0fac1f3863713ca0abc3359067131e07942c58885111a088c4f38f3326053f0e18f8239006200747e1831f047201dc2258281119e569c7ce506780ee112c1f5802b05864ea47ce8f9f0c6e419c36c915ca60745bc7cf41e9aa2e07a40f589b8a5b727642ff8f9ca53317fc5024c5588960fac1f2863d0c7209fc8814c5387ca314c9a88c55047a330289ac4bb1441423615c831e98a7314c11e8cbe919f00c400e85a104391f8e055829c863f0c7c3f186bb0dae112c1f583e507d200ac7a8916f1f8e0b9419088cf22b62514249908c8fc71f8c7fec0771dc7)) (q (ReplayFast.packedGroup 6 0x23743cf89f90f6e11b44fb82af129d3a2645789c6993728141d588dd0f3e326a4fbc083039e02ea46ec4491f7214c44fb8e8913fe281c4fc851d089611b432b86471e1a13042ae88dd039e3a2a744ca0713f23ee44fb851d089214c4502844b193611b489985f313fa18e43158f0b0982157446e81cf1d11326e64d89f8868b0d0c1a289af2d0225ea96dc3eb07ce177c2f28fe513fd4b1635d9299a2224a16172939c9eeb0fac1f38f74a4370b0c905c6c70d4d0d5e1ab8972a3c7478c59b48938e021aec4494ee39f72124c47149b993ba12e44ed462d8c5a26e24e6cee326291cce4e6873313c144d64788b37273e44d28f1ca37097228a289ac4c5226927c64ee851d13e13ed67da8966a3af2eb448751bb85da0be41e751a18f021dec51b43d38f3a0f4a8b8c6c522e146763629110a2e30f941f4850f093545463bd8793147944ce1f583e7205a175a324c64b0c913ed67da85211249441e17e82f12c693c4e7918f131e21440e51984bf144d3ed628d851d1f6a255249cc51b0a42147449c8fb5145542d63158a1a9d9f084476749d1889618e490d863c86ab18acb1c835513a10b5e1c1844b0c7a0b5a846cf1712be17c45265075a09a07b431589bea09b18ac4b2502d889600740158025005e0f9c80ed6732cde195a521c3ab0eea0fac1f3862b148626e418385df1fca3f72805c96f060e261a7fec5e5130d3b3e1f583e51d9d3f7e36b86d90f493f768ce8fc58bc2179452149898c02262271dc295051e38ea76fc3eb07ce3b7a7bac22d0bfa176a504c2eb05f6096a478cb3711e213242638a3691e3239c55f88f091c728244718f7511c128265048f7509822832504ca21098e28227e1cfb91f3b3f0c7ce8a21099628a27e1c8e711e212fc4714fb988920fa41f384af01fb410c07e85349f6b0fa41f380fd096d3e7e03884389f3b130c2608a369eeb12f425c88e69d5f00bc224813b0062007401295d9121515fe2bf83ab13dd1c661d5871914b1262622583eb07ca3abc35e82090c7a16c24c1c62f13062622317c62f0c5a291a516c51f145919263248a509343191c4d04ecb8dce1a9a51fc5e7147d3abe1f583e5220539de226928493af0bcc4eb4e418d7a3b2a55fc4c5157d1a0e31086829c7309c4a4e4b5587d22d5261fc2e92bc1250e36c95bc86bf0d7c4a147838f0630fa67bc14923c525de08489768b2b16548b84cd18b4e4cf2124c299049121de35d8876949710bcb3343a188f20e8250ec3ad29190eae38a83aa93d752a4a994237814208da066c7f7019909de230957e84d309dc134484f8122213a4f2c03f2a51275e17594b093830944a0549b1886244ca4d2c14f20e9268e0a7954c92ef00fca3f4963889a4fca4a2c27923751f8e1f583e72b390eae03b83ab20991e5e04284368d83258c4d140b9825202e20f4c1e912ba25140f7894087570eac360831d00ee1c64aed89768d8315fc360474f82e635ea1d5c57f07561b0603b878d13c1035e36088d711fe035c4d846c181aa243c06c88c887571f8c38c844907d20f9c3a782f705de0eb41d583a70f2e0f1451e89d7127614d436084b7138228b41a795808e9f1f8c4d280771c82112c31e874f173926963f1831d07a20e0cb3b8e7700ee1e344d2891492ef1e3451e474fa2de1d3a3bcc2eb07a11c6603b87190ef1258e4c382a712c51e5e225844905f20e9caf147798ef61ddc52a471980ee088c38c877714351c6624580da8aff01dc7ba8797140a127418fc2b912c9088e1f283e9131907ae1f283e90d9a126a06ad67b1362035447040db87ca07ac09f857f0446279438c8a1d01b612544bb40db80ee1c6406d81eb13ca1de44df831f01aa23ca18fc57f0e3227944df81eb200e292a06dc1eb0afe279418f89ad01aa036c46d900713b51c66111831f00ee1c644e6c73319a126d66eb81471b051c6638c89e50afe07ac09f84490a2626d480380d511cd1c661f283e90afe1aec24d81eb13ca1c644d2c9b501b6283238cc3e507d215fc35d849b03d6279418f8eaf1399088e4f2831f19ee27ac4d689ef0afe07ac09f822300ee0fac1f283e9143a1c641ca8fa30d7e269267bc57f03d604fc11184490d761c04888874917570b94a5f49eb80ee1e3c0f589e50afe27ac80389bf1497036c50d49eb93ca07ac3cb89ea943b11241f283e9131a145a4f5c8f301aa26fa4f2d16f0afd27364d289ac8efb0f941f484988aff01dc18f8f9d00ee15fc4e682c30d8e44447da831f00ee0b0c36391110ef9124e36283e507d2124a4e6c31f19ee26b403b8223063e07ac4f289cd0efb27c43be89e093cb0f943398cee939b1c0436c8e550d8a269606d89da92ef287406d89c08aff0c7c03b8e3913d507ae03b81eb0afe38e403b879503d51e161f583e5241515fe2bf81eb044601dc4bb96910e671e643c18a3c8aff07ac03b857f0e661e3c7e1474f8062007485a821e8e671ccc971873303d62eac18f822300ee3e7403b838d0d8e3f147da47338e663ff40f5473392ee1d3c0f580771fba1e644ac457f8dae15fc1f583e90e660b947a8474f92ee1aec5d5857f0e9e15e40f5822300ee0f943c2869f197e1d2c1c781e88f0b1aec36b83eb07ca0fa43998e552d221c1c80e81ed1d2e0d0c4e6878513ad25de4bb8a05134a12744b249a5857207aa4bbc1eb0f2f1e3c03b474f83d6) (q (ReplayFast.packedGroup 6 0x7a41418cbc8e671aec22483e507d224c2155c6c12d220aaa159d0a305660adc4a646c18d821c04399928506ad1cce39980770d821c0436c844b08920fac015802f139a5774467915b26a20f540e681c9026e2eb448a8793123d233e22483e907ce223617987e30392410c29947338d821c0436c839f07d60fa43ce873b0e6a3e8c24987330506122c49a835913b51cce39d86c10db21e6c39e96350926336c2428b368d831ccc39487350d820d5c17286f30e661ca436086d7073e0354236873d089618142ff88cf110b0a0431d479785ca0bcc08f8ee28d830354399846d0e7a223439d844907d21a1444284331f72124c29886c12c6a0bfc79a92fe8d83124c3cb81cd125e1b02442c0d50e66441c236873d22662214b1a82e52bf6423464e4885a2661a1423684490dba0bb481b95fb211a344432581c923751cce03b86ff0557253c03b40d581aa25bc15585b18e6601da155c0d5024a24ec04282ab0e763b8a155c12501aa25bc342893b010e0aac00e86bb0b1650e41ab872b1109162e1f583e50bfe16c2155c0d512de1a144c4858b27520aac144828293130b1438383568b1725bca5480d50d0a162c09283eb006200741f4838f071a1cf43968e41043e0bbc1788d090252554414e8087214607a465d496f8b160e1c0e683d5237625bc44687972c6925be2c581cd070e0f543d080d5024a02e40428fc28c5b18b44b7497ba7ca0572481c1e512064b7c0f4494fa79e1cca3cbc2e5079d162e1f283e90f2e162ca824797824a0f941f3879701aa3b8a497c449005e4f6c09d81370e0e07241ab8684910b021477146c18916475a159c2b3054e263a1abc6d70d7639521a2c38507a90a0e6a889c506ae26aa06ac1250506021c06a955085074b141a286c100ee0a0c36c8701073e03549e58b9d11091b061a082830db21c041cf80d52796240c0f4892f0bbe0fac1f487750f361cb48058cbb1a110f4e0e683d311e10d161a286c505060f9c1f580d52d2224bc36c8701073e4f2c48186091e661b021a2c28307ce0fac06a9691125e1b64380839f2796240c3048f3322221d2c684879d0689240e1f583e527bd23861c7828685070354aa8894f01aa2384380968305061e6c4818124929f2384141879b024a0f941f3894f0d8a10dc481c08511e10d661ac88ff068e26aa1acc3590686240a4a7c0d50e0211241f283e90ea224c624c851291c30a0c3cd86d9024a0fac1f283e907ce1cb439f8437010a335424588e1142e132c506428381aa1c0422482830d765a448888749071e2eaa141c07701aa04944a7808705060e144e642838e021d2c629828281ab04941f283e701aa021c21b40d5824a0f9c06a919d05e60b947f98931273a3e724a7c12512770f9c1f2843692630f941f3879681ab04941f283e70f2e18a436c8701073e24c406a82250c6e002c669826f12fa25bc48cc0d911a1035649886d90e020e7c314844b07d600ac0f489190016456c06a49198db21c041cf893108960fac015891922ba1cec3a382e505de01dc6ed83d105a20efc4d649198db21c041cf81e901ab24d406a8918926b1b64224802f071e058c0b281c1039a224c09e89cd058a58d403b49318db21c041cf892f119e18a422583eb005624c4b1a935122b601dc33e8ea71bb612340a983bf121e3fec4ed49318016330a497cc030249242e14e8658920f11243ae8530863f0c7c4f748f78b421a0a35ac6b519ba4b4c391478582421e149e546c1a26a1b020f3c2b903cd237647b82b9120d223617c82ef2c69209e1f583e905e60bfc39647e385ca0bbc1eb47b785f20f5a3c0c1e91b751bfe8d0915114ad1a164e687a900ed192e2918a3d145a24ea291c523126a147449845238a42148c510460d88923ee429844fd8c1e3b7c30343a3a09a25721cfc3eb07d2486a1c4c08327150d1696b90a2860711243648b5285af0e2414342258d864442092c12513b227e4225879900ee08943d38a070f520e7c15c82b1056e253c4c9897b0fc61edc39c96810cae271c4d792bf0dfe0d14181892f081a06b44134225844a0b5c09289f913b21e6403b87ab295211b422583eb07d20ae4158894f132626241db86390252500c3ad86a70d7e0dae5ee89f485af04944fc89d90f3201dc3d58a0508da112c15c894f131227f431c862b1a110896112812513b227e43cc8077295211b41f583e9222258d439686c7135e3a241a182ab93da378a112c9f9024a27643cc80770f36280c1f583e507ce0b0c16282e505e21a444d789c705720ac415b8343129e264c4bd92db1e660c1c0f282572a8e181a092c9f900620074012802f05ae08941d6879d00ee11b41b582c505ca271c1eb83d10cfa07240e68cb1196e24bc092890a844b0b5c50389f90f0201dc3d08a03089613f44c9865b0c960abc155894f12f64b6c76f968113fe26bc11292071152223445d85c30d0a0e8a27ec2d708da27e43c0807709fa1e8430644fd8e7a0f2c27e47b787d60f9c32186471e6227fa306d68d0f6d0dae3ce911100ee1aec3c98a0285af326c50283ab11ba0fa41f382d70ebe12ba16bca05075627e446e846d193627dc4c98e8b07961e7c50183e707d63ccc4ff85e5075a1b6422583e9053e0bec1788229096e18343ae8f130d4e18e431e82d715820dac7574e8b940a0eac3cf83ad2d161eda4fbca050756) (ReplayFast.packedGroup 6 0x794b438982840b0d047e285bd00ee036c4c182051b761824360837d0f551b0603b80db0eea1df2102c98306823f142de807701b61dd43608609040a1df65218a55060e26fa360c07707ca37c2111c26d044615f41e4427d80ee0f9413d827d1d2d192603b827b20cd163603b80db07d60f941f48cbf1d2e3304396430b8616158c98d858c8aff01dc06d83eb07ca0fa46768ceb1dc21cb413e8ebc8afb112c31d4223856a088a27ec3eb07ca007434894cb0b71088e11183c980ee352a111c3c904da049403b80db08960f9431e82230c0633ac67696348447112c136863d0936007411194cb09f9088e2de807701b6112c1f282252c6a195c111896689fb01dc1f28cbf04ea333a24dc07701b61cf41f28cd719b258d21e4c26d079211be2ef807701b6112c1f583e507d23c5c31e92e90d861cf4105846f259e40b4b1a879d1f460a0c66b446f80ee036c88385df024a3384b1a82e52bf50f262ef826d024a112c22483e500561c641d5c08729c50dfe1f483e706fe4c7c49688cd11ce06b446d43a3839614521b5c4490a2a0c7ca8243378c9226844d34125824a0daa18fc07701b60f941f486c509361cac72a412587d20f940928498862f1b0447941258d921afc09242bf9d8a128476d42238c8e33d20f7c07707ca07ba092c89b08da01dc1f28125057e0aac6768222857f049444d860708da1b6c111c07701b60f944fe862b140a1b143958e5503df59346714125913601dc06d844b22a60f941f483e71d8a280c4fe85eb1dc213f463184af28fa3b6a03bc2bf044601dc0f7857f07ce04943d58a23010e18147e5857c857f07bc1f383e9063e4c7c1d1831705720afa18fc1ef00ee15fc3d38125057e0c7c3c283ab0dce112c11186391fbe00741f483e7079210cc19b943918c10f260f780770afe1e9c18f878507561b9c22582230c723f7c1f483e71a120cde72a875d095e0e8c47142bf80ee2594111895d0d620f2449281ef129a1e142bf83ab0dce1dd41f583e507d204943d385f91f460dfc4af894912aa1b4c2b182bf0dfa0d2419b88b7109211bc46743c98f0a01dc0f7857f07561b9c1f283e90efa0f24467c49912a50f263be878500ee07bc2bf83ab0dce0f941f48499079123263ae904305e639523bec77d09020c7c3c2807703de15fc1d586e70896088c31c8fdf08920fa41f387a70a2212146858e550eba12bc446c9dd057225523bec4850902059c24f831f00ee112c111863908920f9c28885331df2128478d43a38f0a01dc0f7857f07561b9c3be431f863e0e8c11181ef1d490e8e15c822300ee0e8a18fc07703de0c7a1e9c3d30bc217b44af478584460f94018801d07d20eac872821d131a15f6225822300ee18e42be82232c091e060b9911487930ae44ed43ab80ee07bc16bc7ab0afd088e03b81ef0afe088c09285ff0f55088e092822300ee07bc2bf844b08920f941f4802b07ce538c3d580850d7a1bcc175904311c5088e1f486c907ca12620f7c07705ae11241f281ef0a2a12520f7c44b00ee0b5c3c286c90c7207ac3c083ab024a088c3d183ad0f2e260c00e80310f2e087c0e6888d079236f45ce81e9130e25fc0438255099656540f7488d87ce5a2c22388279fe63e723cbc383050d1e163be82d68447088c16b478185ae01dc22584490062007451d878114aa1afc18e8125132230cc511879f0de607ac52789651f72296429886570bfe26fc10e89390c8e291c0f68eaa8f0301dc51d83e907ce1e14515931f0f011e1603b84bf14751e0626588f286ff0fa41f3852f095d07ae224837f0a2a07aa399c38302c91b0631588ea85af035403b82d70f3e0eac50d83ad1e9a1b0238cc3e50f091bfe1f293cb02421e0227cc2290cb113de27b8a1b124613e451d44f7968a13dc48746c191e6131c51d45b19c2a36944d18e0a85af0b5c0924493923e2324264890e888f0bac83f43db8bfe18e21e9ca3f12b90b5e03b84490a220b5c9978fb911c50b5e38c8449005e073c1e581cd039204dc5d691d71192131c48a42ab87d60f9c7ee8fe511a901de15580770d8a03520f7c8d711a207bc47540d587d20f9c89a8b3711e228dc25c931f145101de06a82ab024a0fa41f380770d0a4444179904305ae10cc0dd8f9c85af0fa41f382f32086112c22483e500560f4a03bc07705560494225844907ca00ac3ce8fb905ae0f4ea7180851f390d1e8b8913523c50b5e06a82ab024a10cc16b80770f3a3ee47ce8c3d263a209c82742d7855601dc3ce8fb9039e3e7203bc2ab08920fa41f38077139a1bfc38095dd05ae223488842d785ae0aac03b89cd0dfe1b143a283d32a090b5e155812500ee2734249933111e10aae9e786bb253216c415586bb0dae1b0406a844b07d600741f4873f0e5a11b417282ef05e2162c95186f3287210cc2fc87970cae02b41528285173a428a155c0d508da1b04b4886bb08923ee429882ab25460b5c1a38ddf07b627c415c8fb487b7278415c8958868f262435d846d2546124c7dc88dd062e0d1c15c8948862f26e44f042d78d76035423692a30556112436096911f7214c42c5898907b60b5c18b43db8d821c541ed8031003a0f9c10e88e103d20a0c7488de31d32377c74d80910c2a117424284d70a76111a155c6bb0d820354155846d0b16262436b801d0e560d5c1cf82e50de61814a1c873311c2)))) (q (q (ReplayFast.packedGroup 6 0xbe012812501aa17e435d92a300ee036c3cd8fb90c1a26243d086d708920fac1f283e9005e0d5c396831f0e56238c06b83372262192c09e8ed11cae377c0a58f2d11b9035e03b80db004a112c3cd812501aa17e432b8fb90c1a0f941f38ed71d8e203476e40d580ee036c012879b1f721aec36b80d30de6238c172831e81a70494225844907ca00ac04294e280eb28ec3158a30804b01d401282d680eb009406a80750936034c4f380d705860b144dd834313a5035e03a80d31466035403b80db0e6a11241f2963522221b7481b8a51144e147467440d381aa01dc06d873b01ad009606a807701b6009439d80d301af1b6c06b40d380ee036c012879d00ea294406a873d0e76034c06bc3ab2c69034e03b844907ca1b7481b91bb19d20724291402581aa049422581210c7a18e40e381e703d20094069908c804b048422580d500ee036c31c81c703ce18f436c812507d600740158025005e0f9c2eb966f0eb60bec17882e91caa08940f5811701ad07a6090844b01aa01dc06d8639038e079c31e86d908920fac1f283e719d607a42eb875b1caa08942888ed309ee07ae0e6835483d3035409081c7089618f403a83eb07d2293c4dd81e906ca0d3c48d89d3039a3e8c112835483d301d4526807701b61dd406a8121038e26ec90388ab10ce293c519844b0c72079c31e862907ca1a0475e8a1307060c0a0f3c0d50c5201d4092807701b61dd41f583e90bbe16742fa8fa3149a293c4dd89d30dfa0d3c35741c78622112c31e837d13a1048603b87a301b5035603a812501aa04847ba83c91309048606a81c700ea048409285f512be04942fa82b51309071e06a807707ca071c4c18df2838f035400e803104360484934807701b60fac1f283e9038e33bc751872d1206378c75882750615071e06a801d0062086c0e392df0409071e06a812124d218240e3801d0062086c2ef807701b61dd41f283e703d218b474e858d197e079c72a86f70e0e1cac1418e9f0c923a4c4c388c5131625cc903834d065222a447d88bb039a1b4420690cb1ccd079e06a801d0062086c0f4858d068218b4362827d128225f415781e712d65a3448c41c780ee036c1f583e70f3a3ccc159412181aa01dc06d83eb07ca0f9c1a3871911aa04840e38ced0dfe260c2eb91330eb60e7a0e3c07501aa261415581210afe18ba06ac12507d60f940f780d5086602140e38f8b11e1071e0f780d5024a10cc043807707ca23546f840d580ea03545268a3307d20f9c88184cb263e23b206ac255024a01dc1f28031003a1b6c7ba836b0bea071c0f580d5043a124c69d8cb91cce0c7c1ac449380ee036c1f28c83050e0c7c237c3cb0f55071e03b80db07d60f9c0e38f330d0a124c3d141c7824a0dac2fa86db04aa068403b80db07ca00946418d250162029c06a810f063e0c5c0e387aa86b308f483a895c844719bc76141ef80ee0f940f78dea840b0b0c03b80db06b21eaa0f7c67504a907ae1f283e911060352090c07707ca0aac770407580ee048403a80db0f5607ac06a412180ea0b0c2de807701b60f9409082050e7a58d41768ced27a2168427e857c824301d416186c7222207bc11185bd00ee112c1f281210cae3b84773846f1d9e13f6b40860888df191c4c543ab87ca1df21b5c3e507ce10e4092407586d601d403b80db089611241f283e9075618e431e87ab039a1ccc9ec8510875701d41b5807701b61cf439a873b08920fac1f4802f02ca058c0e681c10d0a3e8c09e436b83de09561f280771be504861f282230bbe3f1478b812104123ff2102cfc50bbe04942378f1701a7021c85b407583de049403b80db08920fac1f283e9005e0f9c1028cef19e23b1412a8103010a0dac6a68ed5006e014c03a87bb0fb6226c27b872d1bc6054c47f890f01a63ac48cc93111cb109561f281ef00ee08146788cef01ae0dac24a420587ca0fa410280d70932089622586c50d9218e2102c07701b6049404282050e521cd40dd933129523952102c44b0c720c0c06a41ef83de04941f283e7040a180c0438438840b07bc2de807708960f9410283ab044a195c27e83370d8233cc12a422580ee036c1f283e907ce08943ce82f319be19948218cf30ebe339c250888c89fb1a14249cfb9070a0ea4b458f9c875707bc31482050446261c27e82251316191c360897f063e2afa102c1ef0c520fac1f282050b721b2406a430b83ce2502102c1ef044608144c389412796079c4bf81eb157d0816092807701b61eac10283cb07064cbc185420580ee036c3d187ab075a0f9cb458205088e0c2c413835588921444399430b860623c2102c07708920f9401781c9039a04dc4da8303092507be2de807701b60f94018801d1f8a08140f789830756182475e87a30f560eb445786ad03ca087418595c3039a0d52356c62905110eae4c1862900ee036c22483e5005e1e8c3d583ad0f2e3eec0e48137136a58ea185cfc500ee036c3ba8a55148e2594356830a86b31b1c888868483df19940f74347824a112c22483e500560eaa0f7c5bd1f8a08140f786c104ab0c7c06a41ef824a01dc06d844b07ca00741f483e705860b1417982e505e233ac0f78cf319ae1824219865704aa410c3ce93f5068e0d64392420580ee036c1f583e507d2081439f86650d821cb43beccd501a91b0603b844b07ca4b3c67a4205840a) (ReplayFast.packedGroup 6 0x495469988530ffe15fa296d2771a3d13f627e8595232a16e227ec4fd0aba115423588550f7a3d5c296460da85a07fa301d2731a550c0e42a87bd07da014c01d9177060517de1de956e8baf4b3c7b183aa8b7319b478f45958cda3b5a2c6c5bd242d162e0a1882284bf1ffc12f457fa72a34822bec08f103514b63368d5a8a4719b470c44fd8cda3aa2197cdb71eb234aa11ac7470c7107fe11a8d9c81d71eb4075832e803b00740ff405f803a017a107c01d041d13de00e96448937007443840fb803a03ea113c01d044d03fe00e80fe89270074b0840f3803a03ca115c01d0455114e00e8f68882b007420a444b803a466a224c01d18f510d600e91c6882f00749fc440d803a45f21b8c01d06e10fae00e902887d3007438143e7803a4a1a1f2c01d236d0f4e00e8f5a8793007479b43ab803a114a1d1c01d1e4d00ce00e8032846b19d411a8da6854b14b403b4235846a3474152919507b50a9633a82a486c309fc9a742a58756369c1b08d9504fe0a9430e93a31b420f246cd4361803a0a9430e8d9b18ea22f433d8da507461d1c9d1863904da15e4a9b8d971ed2075c1b08d6087470e8c6cd42b38ffe0aca1d5cd9b0756369c15283c91b420f4c1edc67b1b490f4e63a88bd08d245ec05b43c9807e519a1d5cd9b1b4e0eac152828116f219f46d542bf803a3da4a9b82be875736646ca82d1008209e422a81651482368424690fb107220c441b87fb107a1f54072800d00123d3c7b381f105a636942bc82390b7a18249718495163d0e8e6d0845528690e7e06a85da86ff221c8ab4359851a04be19584df02e6464c3e387db0ffe0d64097437d90a23efa1b5c8a710a10d9630e827686c3010446083f3055e3cfa1acc00d04c50d5e388833c86ab135c29e8502869b11f49b84347803a40d4049840107fe166cb0b9654866f56a4b3640cf8072033a194c7c3232d0c7e1d6879d25110c5e3af882a8617473c8df4303807601c4234885310a220cc41e83f3220a10dc86c42d789c2446215fc28124fd0ace9ca8d96855716b432042a3806e153c15142a58cda36a2151c10d1cd50a0e4cf8f5684fb52844184255a4a63d1a11ac071208d08c634784f2844b1ca48aa42058436006c0f086cd0d4d07aeaad8e0883d302a40f48e0d03d637e4aa88deb113e515a0f5c4ed1c1211741ef81e91c1a02a469484d5130220fc90c8dc883d307ac0f441ef8caa0d820f4c1ef03d237e20f7c4f109da05ec459806903de1724812829b1bd61dbcb36812883df38443358e0e83d713bc6468c9109e23f842768e09089a02a469481f90c721cd439e86a703d607b6aad8df883d7165414041e989da382405481e7aab634a20e3c8af0f5106a611685f71f59069653281ad03520694535412588f211ec8da8b5082431b2484a40e7a9de4e048ba8a4b24063e54ac840e181ce000c07041178cf636ea06dc01d23ee31ec40b40d7a08202da06ac01d046208d401940d38f360a8a03bc01d215a563c3b74075971e3eb45c84031884a4c82017c4210832450420b402b8466508a012c35b0d690076017801d0d520494012802b0c52162c1f283e9093200740188a470d6e286a018c01d0d6601d2015c07701b60094018802b005e007435486d7024a112c1f280d319ce3b6c72a86390eb617fc76e86671db1034e00e86a901a901d63588a10806300ac017801d0d520094092807701b6112c1f287a70c1a0c7476d83db0de500ae012812500ee036c225802b00621e6c4ea902c806300ac2258031003a1aa401286d7024a01dc06d844b07ce17fc415875b25ba3952015c02f00ea00ac22580318c720f941f380771d8a146c00e83e9095e12840188a2a8057049428d801d0d52009403b844b08920f941f4802b07ce17fc25794e30de602bc055819d0542313c494899d0a3e266203ac01d0d52009436b83e500ee47bc72a851b024a036c1f38075094210d476285ff0d0501d600e8025024a0f941f483e7005e12bc21a8a2b0bfe00c63588a24803b045c0178025024a01dc06d844b07ca034c2ff86e70c72079c06a801d0062048476d81c7005e01d41f283e90972220c85a80d68243112c012812501a600bc2ff863900ee11241f283e7024212847628075098214ec2a383171d820e8c737412180ee036c01280d30dce1b5c09285ff03ce035400e8e550dee17e42ef802f0eea28ac5108a25144e14ec31585630e42161c41288b6803b045c03b83e5003a0f9c1618cdf2872339c65f84a1024103560f380250dae01dc06d844907ca44644838e5501aa33ca0f3c0250dae01dc06d83e907ce12bc4648fb881a7045c012812500ee036c225844907d60f941f4802b07ce10d4a7180af01a612bc7dc90430ebe1e7c17585d706fe1bcc73a86bd07a5034e1f2802501a60fa44c688e2822f009409283e507ce021c3028438806300bc01286d7024a01dc06d844b07ca00c400e83e70bfe1b9c31c821d1caa241c08b8ea31d3a3a8425081c7945618ac512411780ee036c01286d70dce395448381250bfe0f941f481210932045a090c9b3144a07b44aa4117889600bc31c807707ca0f9c06b9075057d035e51884b9142103560178025024a01dc22583e505ca1a4437985ff0c721994677402f804a049403b80db08960f943cd860d1f7203542fc8657005e0bbc1788cf319ce0cdc32580a50549)) (q (ReplayFast.packedGroup 6 0x1bf679e8dce8c8f32cc205840701ae191c33a8df30c7b1bf431e8dee8dfb561433e8d831bee1bee27381572aa5191e0389195008a10c49b083ff0b46123c33a800b194a1bf437d86468dfb101c28d84a10a861e2461146fb9ca22e7414289788def1d1c14046d58786387a368c61d20b1102e65986d11bda38546db91950816385a368ccb30cea1b440d146d387960a02368cfbf10a23d1489e86c10d0a37ca360d1951ba11ade30e86b5a0d6499a2e1c0bd0269165633d86751c95162e28985150d8a53a48cc4587a56e05fc94f91cd2b050b3e2ca8e468583032409e41f38ed2196a067c057011a0f7c06741d9a06a22d42d3964908090756311857682e3138481b907c82df00ec4b4410b877a09c42c540cf819e0772071c0370182023c22a8f57047a314481d87bb0f724bdc16081d903aa1f443fa883d02e205bc87686d30b86223c44b8865103a0b3c08581f301c61adc2c346afa0ca0eaa301c28d13d10dfe01e83df00ae120c222837e802700f4009436b86d63d1a1bfc1470182023c0eb832b0f621f747ff42e380ae0dfa166c455286103b681d845500724b3411e8f4b0f761ee497b82c103b207543fa8f45107a07cc7a492a9220a0b3414986d501da0b8a280c73b1d7e49920eec1dd29d513f602988050f761fd491241dd922e0772082c67b02090f9627583aa84770a9c5f1410581ae07fc2808603208e13f411d81051ae6068e7df88511e8a1aba082c23b020a19d4712410588aa495442a884d10a2212c4299049012608ec6508557117a18748a4810522f2120470e84d50942215c80781a3099d08ee23480b70b4e10c49b7848104a2017481781030d660d040f2937510b61fc442a884d0aae053c11d8b7707c91ace8ca8287136113f682381ff0c06035c27e95491be11abe89e8dce89fb13f433a86b300aa1aba359cd7517d637ca357c2510aae1abc13f90c106c249fc1c6837517521ac657882b516111abe2ab816514821254ab18b428d5b19f46bc46a98bee2cca342c61d230d180e0ff86031ade55147a28d6f0d0344f46e5460383fe180c34086751c2d1a0670a84550aba11ac4298833232a4b646f6466382ce0a2c820460381ae14040ff88bd0cea024c70a88b5192a385c30e86031bda4524325d17920ae54ea312c4eb0c4a0eaa324d13d1ba5191e70e8e1f232a34b2317ce2b0c5e34ca2dcc27f268116560948ed48a0319d42804565800a40ca280c5010b2a50942348d008a0314b40ff95490a450f9618384d284d319c471440d783fe035c134867507ca38942b28d73185a387422585011b19159604984530892139c70e8fb31b190f96a1688bd08d215941f285b9117e191c8ca8d75185a387a323cd2d185a34622dccdef185a35a21f2c8bd08d216e432492750c8e32946ba8dd11a62075c022843126c20ffc2d1848f007a444c1f28d8e8c9337cc6b4863d86ca18b633e8df68b7336f43238db08acb024c11a8ca51b7a37cc2dc8e1f246e34c4022843126c20ffc2d196172cb215922dccdf3194a025c049907d0b7218f415f45b9812637cc6e88c590c22190c01c88190f761f043dc87f50ffe20f42dc9104846b187422992cf046918360498503889204a215fcd311a32024c2244235857e4b9c11a42698a0607fc06b866308aa15742358855109a214c3ff87d1285a22f46548dbf1c4e37d493a8d33008a10c49b083ff0b26168c240803d021243242678a0f094236447108d15031e09a46e945038c1a140ca12866d012e11a431780b28a07140c306c0d703fe18ac316860d284a19b43178e21246e34ca316c469285a18b46b98d751ad2191e8ca80b28c5b18b4a12463d808a10c41ff462d8126138445e862d075518be71391951be918b63368ca91bea497c33e933f1c5d18ae3368dbe8c3349ac68f45b983ae00e411e826f281a07c42b192830d72223c43285868907120c89e457f8ebe516481f457d8c3a454a280c501251915966f182e1029a53b2281d41303fd140692c910881af035c27ec0971a29035e33a80d71aea389427e8df303fe385c6de92751a6210c42ab8285173a2f3a27ec4690251121e8e68538890709bc14695f50f8d07de00681f68477155c24481091e1e1f5c07041dda6ca3d5ca6687b8837f461c6b1411187d2175a06bc1ff0c1a13f42bf904701ae46540888d73185a229470e844b1b1904468ca8ca103fe115492a8851109620f442990490aae187445e845309aa041470e84a10a4a10243aa85bd0cad041622984d501264654a49844b261e574c85840d788aa495442d87f110a2212c41e88591016214c3ff90490aae18742348db1230e35a40ee8def01ae054413c9061077a06fc08281110475077626b84a10a4a10243aa85bd2cd9035e30e845524aa21448c38d6910a61ffc824846903ba360c0c7858f1b8a035ca9681d70516423c222826483bb115492a8c81190a214c82488590aae18a41ef814509ba15f4867867d0a06120c2438df70df61c8c3af88b72cda21246e285bd0aca077211dc16719023214820828b1b8a54ac15d81d7088a186c30c823b04c6140c280936d0e3a120c343458d8b52586a2bfc4fd0c3a18340ff8e151bda36dc8ca8d2b00723d5c7ae87b91c2620f433e91050b1a386a27ec60d03fe13f42bf91950b2b19b4713457f8c1a14b63368df489fb13f422a852d24ea) (q (ReplayFast.packedGroup 6 0x127c86a8dcc8d0340d46238d311046187432488b50d4e1cbca9d462f8cea068c067903504aa101c0ff8469001618bc03886c10c92436c45a86808d831df46ba462f84aa101c0ff80cf08d218bc38346818c3a54ec39786a72cca31b2325c7f108924de418180a90dd2318c6b38d5f1f222034195855b13950a8e0548d70834719d4151825508aa491c0d18e171c260d9470d868126c5068e1518fbf10a23d14429883303464b643f242a38cea068c12a840703fe033c22a8469001605d430e86c1116a16843258053059a0a8c6b78ded1c26024ca3693631c36418c93187198e6a0442360c1a30c961f740d194690d0b19ec6f8464b880e07fc22a87b10a9e11ac429883325b2180e30c8d24834719d40d186c10c96180c6e5464b9f7e21447a2913d04aa1a146e841a38d82068c33a8255019e22d400582a3192a35bc70b861d2292024c32546c18cea1c640d186c11a56465470b46c19f7e21447a2913d0d82348238cc1a304aa101c0ff80cf0cea18be45a800b0e3218bc04980a90c3a4524623864a8347068c20380cf08d201c421d916b0cea50720d1c81b0fba19ec0d14823887645ac698481b8cea101c0ff80cf08d21c1e317916b087619ec383462f8c5e35d2406c0a91af11fc60548d648d0321447a286808fcb44f46e2417582ea37ca3eec67b1c291f5e33d8d728f6335bc0548d2a84ab09543cbc66d0cea38aa3c2d2d91a491df622a8d3100a6556c8688e1f11161ee2317c0a91a61095612a866d0c5e35da324c48f229118be391862f1bea458c324462f8bbe18a41f6862f0c06374a391c67b1c4d095620381ff08aa1c8c02982550cda55ec7108f1d093e5554954475789c25132399c01926250956391805308aa19b412a8e1887cb18841f247258c3e518a391c40703fe02a4390c66d1a651c7606a966e8dff11e425746fb9c46112470d462b8912563230cc0a91ad1184e39d857d0b52165c1fb93568b0f0cac4b844a384de35921bed03f05ae059c24f8fef244d0c0e9bc81570b0d0a4624791e50eb61e8c3d383cd0de5033e33d80ce85070ee45b24255a1a64af20eec4e5075506feaad8d7081c7534c70d40d7822a3e92067c0e308aa101c0678dbb03ba035c68f803b0cda36fc33e8dc1060606fc6b1891706ca4d941f98db9090215e47a394e51b6d06fe63b8235254e36da06bc40701ae19b46df861d04aa36dc0548d63037e0df212acdbb0cda36fc30e84550c32358c0df924710a236e49b182771b81077614180cf81c611540208255019e55e469740cf81c619b433e825503ba101c06b8291019e34cc69a8365065f491c69642918522010422a832f0f761ef4419885507e253ac9538d2b09721bfa197c04108aa0cba148c6750016101c37d8d77195234cc71792651eae1bfc181813f02ae1eec24f94eb1b221f6c78e80c11c42147c8e041dd8cea11a42038e251a6205d418181dc84ab19f433680e3008219d420380d70c2609547138e29015235cc1b28e1d2b4a0fc41f984810af2539487d8e1484ab19f4020845504aa18ac251861d248e1bdc13b82908def4a9c70944a388aa128a315c67d04aa19d400580410c56187437b83f30af20a4a37bc61d230e20c2315c041195238bc932813f02ae364406082e31c424cfc24092d91f361bda12ac041080e18ac22a80a904a918ae31586fb8c3235e439d964325ea35c237bcca91c5e499409f815702b636444178de48c27038c2348e2b02ea3ca4ad28d0d1c3d0cbe953832e8a4709bc69044a3a54e3862149cf610dee18e2148d2a71c3509569538d6e82eb04a46ba40ed8e521e92071c5230c26101c06b82550cda068422a86750c5e38ac0298f570dfe1ee424f84a109463d1441e8e2126ba4de478e8de51aee09e404d922701c603b4148829302ea1d5c44887e48a4709542968613080e035c12a852308aa153c235885310a221543ff8f450f7a3d5c33a862f115a4e5437d87071a5d1bee37d87199a3246546ba4707815235ca37dc0a91a411ade36684968c5702a46bb425f915a097c3e3461384aa18aa205d12120210dfe022843101260ffc20084910b26592212ac37f080e035c12a8d691be236c42058ded0c3219d46f9440b88aa153c23588550f7a3d5c0548d2484ab101c06b82551ae636ec3098e150816387478e80a9093e1bfc697440b89421bfc205461388aa153c23588550f7a3d5c205c0a91a5d095620380d70df6024c05482550816186430986b71e3a57f4270909906e2526c0328ff314a6410a35bc6751c3d1866314800b0469184e35b948e881731dc11a82838cea36f212ac40701ae1bec054861904aa0a0c205867d1a69102e22a8f570f7a215433e92bd1c350a0e14181870126447483186750c26171422684eb09d2002c20585d721ba1bf639a86388507115470982831a59095612a867d1a6a1ade25086fe84ab19d435b82548c33101c06b84551b6e153c23588550f7a02a430c46fb8d5a1bf46b78d63080e1bec6b8870389c2318c81f81c10a251bee25086fb0dff11547ab912125511bf66b184550a9e11ac42a87bd1eae1bee68c91950cea35d2323c49f2ad1102e22a8d311aea387c7ab81870f7219f441e8e2d29224d7212ace171a6209547ab437f8c8e36ec205840701ae1bf471286fb1c3a112c9bc8d8d1bc20dfc6e746fbab0a19f46c686fb1c51) (ReplayFast.packedGroup 6 0x7d60fa8260859b19e46fb41f583ea1604ae5409d8af202746db8d431a5600f47aa87bb0fea49246e5409d813a15e4130c2611b62371427e8d2484c318f46908c491a3d07c6a5d85da81a318741ef840701a209fc05580ad02ca29040f886390e2a0b346f68dcb1a56368470a8ddd007e02440299093048a041c1de87bb0f821ee43df87fd10161fbc0858369057606dc6c4832704c2059c2e187ac859b0b34243cdf11a5e47d46d242cd88a613540fa8d251bae366c01b9093077a44a43df41f5891a4ac487d41f184fe101c05580ad1482059430e92cf00aa18dc104821110561a0445781f11a5636846ee8107048a0ef452e968b15d507c62bc805502ca29040f8863d048a375c57c8ae9069e2b9a0f8cd2518863474251867081a318747b0928b0b56166402a882b0d5a224c056816514822c342f285f1161606a457140138166382c24382cd1b6a03446948dc9232e1eec029803d047e02cc1ef809103ae004c0608d870896382422e924a81a303440598e0b1b6a08fc14080930c3a45e46e481d703ea4c3c23a84970e86498a068c0b31c1636d411f80930c3a45e47038c8d192203446ed815305a207c412c8ae316d2058c17091e722fd07c6022912505c22bf4054816481a302cc6da803d1c1608fc1ef85a71a5209640299197127a1eec05d87f51b92075c00981f1018203446c3815515c5169e049861d22f201148928dc903ae07d4b0d840483eb00f4049861d22f232346488579292607d470487f31e82479c6c38a450152367a166c2cd090f02cc7058deb0b4e02cc7058deb007e101c70390fb10761f0c8498d29106e3dc43ea88311e8212340548d9f217606ac7048d87031e13b431f827f02ca04e409b88af090d18fe0598e071bd6123401f90fb1c1620ec3e190931a5202a46cf814f0c7e05945bf463f8166192a301c27104f23a52291c2e505e2096ca6544a388a6083c5ed417582ea148c2518b9d080e1874049826d1ec24b3c945882b0d02180c13c826f1b8631e4a4993b68c0731dc6d6949304e24edc6d744a38946358a2c7c26f1b91148e0ba80b30a46573c0299405006e20442c78db08a47148c6b48d731ac631246b245238ba202ac2918d1e8ba3382c6f585a79b6a15de6248dc882eb09b40ba85a70aee180c6ba457784da15dc3018e171c4a00dc84987bf0fde02b46d3814f056e22822bbc071016609b40498047192238346468dc90b5a452430e912522f209c431f84751bb60fa49b486a7141220840f085770ba20d8c10f45a782ea014c2d38d691ae63d946b745a780a6169c3608e171be63d9471246c184da101c7b085790b56166402a86ad0d811dfe2468bcc8d8318f46e282711bad1ab67b0861d0d02024c1d5882b25161cf49db8b550896250c0568fa305861f8c9de468185ea3eb47eb45a780a602cc2d3463d807643f484945a79c1637ac7b28e0682eb09b405985a702ea35b431e86031a6d18f65da8d7482eb09b40ba80ab1a62180e2d68f6082eb09b470680472292187489281748b4f02cc31e826d0b4e18bc6ba8d730cf24a2c39e8d788b4f09b405984070b4e180cae08f610c3a114c94585ab10561c2c3a6875f015a02ac6928d1d0ce342ec696460384da101c05586028b4f09b430c85a70c9738347058deb0cf24e4464f463d9ade381c0558d2a8c5f35941388d668c33376c1388dc88c07310c6988d251ec21874246803f10564a2c22985ab0b321c5439e84d5128634d49aa853f1a59169e0548d28865f1874197454b84fe3d821e2c15b078a07420eac1e103a9115633e8de6865f09fcb3842cd8c3a45242d68453054711d424b86c50c7107663bf8b3282eb125c23a8452820b068405b40cf8b4209a2059c67503b202cc0828175034222f4067866d195238ac2d691490cfa497c8a98e2e84d31d1cb3041d98166152c29640b382ea033c22a867b059a076402b80b304d2586493c832e84d330b470e40b38166076402b8105019e0b34023817508aa101c13496190b4e1014631867124f234d2134c67b01660764082837d04d102ce0ec8097019e0b3433d82a302ea06842348e252c3202ca0ecc0cf02ea068445e8105054619ec1668675008e32946ba8e2501260762166c2a30cea0b322a5d42d02e90b360ba942d1be50afe27082d70e7e1b7483b42a382ea0684234919f0c3a04140ba80cf0cf601542be86390d5a01540d0857d0c3a09541ea85f7117a024c229844909ce143415182bf0a962cca15fc2bf0c3a015412a81a102864f9c63f917a857f114c2738d8d18e245ea151cc9922f6387212ac27f29a9068e22980b6820b101c0ba81a1020905d633a81750346095415192471c3e0df452442a382ea068c15192470d82512a151c1750c5e068c12a84070c7a07fa0bac6750c5e068c12a846902ea0a8c02982bf0fae024c22482cd0cf6387215fc61d0016033c45a85a122a618e439787412cca1ab2151c1a308d218bc0ba8255080e07fc15f860305461864224937901521ba42258d671aca3e446af864b0656122c4e44603880e07fc31792f50c050afe12a81a30c5e349415f92f51a5918be31786810346556c02b86c12b0d1a0633a86808efb40d4023840528c6496a340c1a304aa101c067846900161a04b0c941d0346033c8b582550cf6328430987078cfa38a2360cf45107a489c89e930d02ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x392334c73d2cb515de13f93c88a8b0fa47db43658c8249fc92642e388f213ca0c4c255031106f627384528313055c27387e30c71004e0c481bd012a112400941bd8166361c0c480b30c3a004c1f380931b9235b489e828d0f8e1f6c3ff81bd1bb64de405b41bd828e424413893b4831302cc0c48d9f1c12004c0de8d8709ce114c6168d6c837b02cc00981891b3e3824646836502d60304522814105c63d046b687e90d6a06f20c4c0b3031238220f3c75b0f45062605981e7002602cc64683650c3a02a46b685451b0e139c0ab9553031238442bb8ddb0fca49b22bbc0b31c1602a46b683bf0aee37222a2c0b301820b8c0a386691bb50d961b280128a4f17140d544078f262cd21b2c0b306ca101c27384531ad9101e1b2840701660f7c6b68db51a5232346c38053007208d40478e0b21261eecaac8dc8880f0d9405984070c3a35b46488db5191a024c229823507ce138c2728e0b1c1237242938deb23ca12bc987857d094227ec8c08e108a4f3124705436586ca112c0598e090a4e15123e5c6c929e612622a2c0b3185a367a293c4e708c202cc0ab95531b6a384425085451b92075c137913d09060a343e387cb088a1ffc43d852704c6059c19393fe86cb0d940598db51a521fb645c8dc886cb02cc6c387ed1c161b5470483650b851fb6059861d232a550c6f541bd837a38423a7c16d0e9d1f96240805701660f0c421884510ba1f3489e8eb52b3e3ada0c4c4e703ca187445a85a10c72062412a87e38e821cbca6191988dab015c36a47ddac16196a3e0d17b04691ad622984e50afa16642d596648baf1874334450585022de2269cf5105ce4a220f5c0ff0969062636d82ff05f21b5c66289c12b89041e0c4905a802702cc0098e0680e718942eb401380e6004c30e80b31a52041c6c380c117ea461c3e74107816634a422581ea8027004c03980b3232a37ac02b84611b92458c9b940738166381c083807309a602cc6da8d291b0e08f40f4c0c1021a2fd4842807a820f02cc00980731ada361c05480b31b3e465471e8dea80e7134c0098505012a18740598d6d1b6a34a403981e922f2536c6f54073816634a40298db5007a08f430e8d9f029e041c03987bf0fde2ddc70891f50d6a37aa282c4d3002602cc28287ad815235b2282cd6d232a37ac87d8839106e1ecc7b8848d1b6a367c0a78f431c12063c8878dc9051609bc0eb922104c9134e009861d016635b404984d31a521eb46c3832d0a0a37ac3d8d1792a7658748a4450589ba00dc246850521f6376c41b83611ee244e23d6c0930166004c30e94771bd645e4a9d914909de4d12269c013016646540548d9f1bd607940a7848d0bbe43ec41b87d50fde2174084855316ee134c070947b060d1b56a5291568b4f22bc91f40138b4e18a4009463fa78e18fa2bbc2710aed1b06197912322911ab62578479075519c61c794788c97196411481aa8c7f52ec279868f0b6d18f6a02823f1a3d186604287588b4f02cc70580b30c3218f46ed8dc900ae11849b987c9108202cc2bb8ac3077e169a31ec619016618f46da803d1b9208fc02b846126e61f1c3e487f510824d9c924463d84fe18f230cc0b30c3209b431ec0b32722170e33c8e108b4f38441b28e088aef015c230937310121f2442085e721d906aeab986588027004c0d58d7484630fa4118874c89fb154c084814f0dc62ddc27e862a837f160412092388357004c6b78d730356346401b90930f761f440df96031abd06fe0d58d19089606fa0d5c0b31ada02bc6b78c6d18d218746b0814f035635a42179175149616a4166815f092e11d448483aa859b02548f383aa8357053c01f848d07e2482441888371ae23d043ea8f71089606ac6af412b8a8204aa009c013059913f642687ec859b0b347128e17015634c401b90930f761ee43e8883d09fa19e471644fd80a61b54b01875f27ca363a243d0bb1c3d0b360598e0c83e350140f88d5284c315dc70541f595e617ac57b41f1a80a08fc6a041758066027623e80ca802718740ba801308a602740fa82611ec20a0430e82610c723d84055845303ea096439e8385071e07c46dd8d2f1c5208f40568da5172a0f0457541f1815a1874055845303ea098431c87430e7a3d841c782cd06f2101c0f8923f0cae0a2c2de95d90896121c0298037280a3d543dd87b90ffe20f4169844308ba36e48868dcc890f34ac1b4c14f1a390b3612c82a3280a2bcc2f586ed15ed0a8e33c8d3483e31cf404983e90c3a02ac22982a3059a0bd43b481f11fad0b3639e87430c3a4edcaf58b5502321bb424b87588547112c3b7818d16ca008409a42618c3a4b3c055845303ea0964049840710561a04056826102ca29041408ae30546501469742a3a5162b8c44985f116190986203861d10561c2c0fa8259054657640af833f04c2350c6958da1058b04644ad4261880e1874415870b03ea096413086372bb2057c162875f09e611d4166940515dd0b3668e8d2d1a36150443c42c5a15a524c16182e507ae0e52151c44b23ce310caad8c9684c34a2c39e93b72926112c16182c505ca057c1eb839083eb16b4068c2a322910276068809d015602b40b28a411fe209642bc828115c650141308d2e813b114c26a861d015602b404e8f610c721c5439e838503ea121c70a41f584b20b340fa8db71a86368470d85811709) (ReplayFast.packedGroup 6 0x144184839b07c208820f8c5c9012601a411a84492be105de8af91b481d3038c05f80e902ee37ac05a80e31922323422984e509c607c2149c5cf0cad07c68f2829282ef038c05f8d2902ee06fe3f68d6c82ef03a40718deb017e07c412c81770b1e06fc6c38e071a52372470583550e7a170a1aac61d0c7215e491287f90faa580a0dfce0b191a06fa0bbc0bf016a038c6ed82791c0e01a41aa8d87029605dc05f80bb03820e220bbcd871bb62d940bb8dc887130a04571435581c63244646861d059a2212191c06922c202ea0dfc61d27d60b3422986390e861cf48af95a70b9e2d1a0bbc32b05023e445b541178dfa457a074c0e3017e382c2c781bf1a51038e314800b01c603a40bb8116852718741494261881e3f5c9d3417781c618a400580bf04c202fc0bb867b1a5d0a466248d2082ef038c314800b002605dc14882351ad622e46e342918fe205de0718629001602fc0bb8261846a02d20bbc0bf016a038c13093eb08a61394271867b0c52002c6f891e502ed098607194050cf609841368b790e0d098691c857902ef15f438340e9846a0d52071c0bf01c6347c0718db701c603a498c8d6281d3004c0718db304c214f426b8f4701d205da130c0e3002636cc6dc81170b9259b43af867d1b8103a622b80690b9259b420f8755093e3fb423540e384c202fc0748d2b064635bc22d804d01c6384c1488e1522e60a2c9788f4525d90a460718e13009a116c01c8c950c52002c30e8241100a4bdc3dd87b902e620cc7a28d890ad2026c33b80951bda0a2c70d9179059a498c27884ef0521038e026845b0cf638548b985c9051659b4978875f01c50c8e074826100d20c8c22b867b1c2a45cc2e4828b2cda107c2a195cf1b9611ac3aa849f10a621443ff884b221a1114292432381d2384c04982610cf638542e4966d0ebe19f437d40e981d2135c29e845707b609841aa80691e8e214442583230b921364b3643239e8e05de42a87bd280a41ba074c54f04c20d541ed867b01261874074957522f238742768cf71b1903a61ed823d04c20d5433d862900160f6c05f80390a0e06849f58069012e004c321852b22e617241458299053659b420f8443030e44744eb8765094e47447f0838916ba2e943048ba3063a0c8c2b18b83150617041ce80e9112a1f9c0bb43898712589c0e8813f2a9618b2221c0391b9a37bc13786f72482110ca2d452b84b210f45c64507817e02ea26cc647083d0f6e1aa8261017e19ec6979173113e0a2c69284851a4201041f881d704de4a9c41c844322350d5605f80b485231cd435385cf0cb1098605f80131bf6349c1308dfd1bf618741e98cf71b09098605f80131a4e00e422b8261017e004c693823d0c3a19ec6ff953b0e2a135c29e8f4710a6215482487bd09fe23a41aa4261a54e37a205fc0bf0a0e0a4404991b524864a5c1ed85d0817f0f6c31480130a0e098426c8db5252e382c7038581029e43ac24688371ee23d0c05f44d98522141c1ed809309b237aa130c3db052209840548e6884c3141c94b83db04c20a441ed8507012602a426c8e708a0f20341edc3db0a0e4a5c08b450780260f6c6d944d98c3a45e4921858c87b7155c1ed8507252e136433d852a8aaf141c94b862900160a44049860d0aae1a12306c3db05221364283860d0dc2024c8da92431b063ecc6f746e1812616346f6460da52e024c27a867b0b1a37c22abc045104d0f6e2839297052202a41ed45078a0e010414886e103fe13640098d85104a18342ab8dfa904b0104314800b1bfa115c33d8dff046a4a9c6fd46e181520a4226cc291002613643708825252e06f44d18e151892372a412c1bd134637ea370c61d0a0e4a5c41286848a0f004c33d8dff232a37a226cc291015207fc94b83da894b31246cb40bfa25a20dc42e87d5008248c426c84db0aa616042838109017e0b44a5b40bf8aa646b4a28862b017e129437186e123e2217a412c09500c654644129178904f1094b299698904b460c212965323cd1f5e0148c108b1b187449b91830b1a45e22abc557028a552a354c5530212469a282c2e9079d0fce1ea86a8852302dc28283f305224a5c1308db485230a446f5850587e61f5c94b806305221414412874702b64de4061857d07962b043d387ab0b6e16ec3b092e1032a0742282c3f30fae141494b88258cf61c1a0c1c18308e1208e35e86f28faf0a441f992970d0a045c3eb80410cf647e470a47f38cf637821f9c0131bf2208c3f98013052235ac6f48c890c52002c1f9815b24ca19f470243f39b6618746ec827907e637f422486e907a636146e382811f22161a1f9cdb30082150c983885310660fcc2bc8ff09047004c6fc87f180261fc23f9c7f3101920461408640901b004c6fc47f380260a446b58de91bf64b1c6d94291a32a1fcc148842500c624dc92184192c3e594c24791b510224de43748281101a0a7466382e504ae24fa406c72f0c270a0494542918fe601148ca80130c263bbc67c8cfb05222032309d1950c2619ec67f4613808a4654314800b052219f433d8efe852315f4309873b0b520a441ff47f38fe6206e2128063126e460c20c85a923d520467ca959104ae0bac25847f380261fcc6fc480d8cf23bd23f9c013232a1fc633d8dfe8fcb14fc26b911e8c7b18f469747e3a78e1a043b7882a81cb00f416889452a1a)) (q (ReplayFast.packedGroup 6 0x2740b1809502ca0704940804f0c3a0c8c021806301520d8c1e3824d24fe4f4c10f802d0f790d8e031804f0086453c0b180950116151424a804f02c6025430e87330bde569c3f843238c3a4b3c07c809d02ca07040b1813f2502013c05a832300d21c1c14c887d073a28241b183c706ca0064a1343c7812a18743c583a2873b02542a2804f17be18749678095199a1ccca53813d08960fa435d95710d8203a42078b8f088503e604e8163012a05940e081cd2502013c666861d29521cd4394905501f2010c03180a9073a021c87f841922be406c3de439d999a1874afc915f0d4e07c416040f982ca0734a5481c102c6013c666861d016a1c1ca518bdf2c4902762389281009e13e47d5809d049a021c07c80b7073a0f1c1e8439d873a11541aa867d212d0e76027804326fe018c30e863b009e10647d5839d1f2e27cc1d18fcf14023ae4480439d809e07ec20c80950896105207cc063010e10649bf804f049a4f4c30e8093082e02a43838f3b07aa290443e84ad01f23c1c94483a316420e7204ed28108e213e47d5804f0c3a18a405d80b5104228247c3806910fa1dec5d6809d2ce2170c26c831308ad1dee7c3817b03a1110e2218e288cb70f6c59d8b3f0bd638a227cc4712502013c666861d0e6a1ca427c804300c60934043824727a64dfc20c87ed175a27cc3fc80b70ef6224c43b865b1fd207423bdc61d0e52013c02181f100c6106412387350eea4b3c666890921fe0e8c35384ab20560d743bd47f9849a4b3c20b87070d4e12ac79d47ed812a43fc3f644f9a5021dd430e8471009e333431480bb016a2084504806910fa13e45d6809d2ce2170c26c831306320d74190843d0ef72c745818b3b2cfe2cfa04ec093013a0e8a27cc7ed02f60b2409a4471a50213e49e284f9009e4a043bd8043229e018c04584950c3a11c47db87010fe752ac32b4471809e1dec8a780630086022c94095f9054a13e424a861d0e66087401481df264a08c423880a90fe352ac0d54471a59e0f5405b83250e0e473c238830089f3013c940877b008657e415284f922d24f4c7e687f10152116c80981d08fe3013c3bd914f00c6010c94095f9054a2eb427c916903ea4f4c17382eb1f9a18749678735199a1ca43538495016e024c3f8927f22da369423f81a5094e06641c447f18c3a007423e932489f3013c3bd95f90c3a4b3c9408735199a1ca43538043054a3e5c5d6914f043a00a40ef932500e611e427c889310ee1bcc32d82e7053a02a40528b3d15b64cac8138e7b1cba38f476644f9975a07d427c848b1be10a9666680950fda151404a861d0e6646642f783e903e204d41da82a52d0a196a3f6c61d259e1cd4394915f03e253123bdc0b501764a0430e877b112621dc32d80a503a11dee04983e90c3a4c940278ccd259e1c1c43e87e5175a07d43bd87e70d8210f23f3c735087a31f47b691488ef7024c1f4861d264a2eb40278069259e3334314916b0832170c23c84f30d4e14a439a8e2916821dec59f47e582f64fa409a84ef0e0a0b2490587328f1704cc99242a993e600ca153c2a916220a9c57542a985522c543c58b168f8b1e4c3cc8c1a8f7b17bc09e88af03e2196c19a829c8b4f05e40e8849502fe4bfa09dc137027617bc7f485a68f071bdc18284548e0f0ed4a0a46fd853a1bee37d82b1055e2baa37dcae505722c42370cbad0dee0c1437046f7915e4efc7c846e18fe6376a04ec09d08a519de5878aff161a20b4580462d8c5a30dc3ca8c168c8f07d4714462d8f1e1e343c38c148c37341c714460d8eee1e3460c45d18cfa376a2a1c43d1bb6377c2a18b388b87002c8f78cb71bb62cb46814305860a2c6459283491635170657682b9165d163e05a81c5282916365058a35099223922c2c3b900ed15ee52f94df16090d6e783835a87e73ce46f3436789d6511a0c6c18d16c907661ea8f07073a07641f98367165515a636e93e2873b0e746ed445588aa376a076c0ed22aa1e922adc55b0a9e3c8206bc063259e06ac20780d686b70d6c5fe8c0486b715a41ad834f17fd15a65f8834917ed14be1da92cf294e0cd40f84195a772065429796728ac759cc14e865a8aaf11cc20f452b8a56376a29ec7ab0eb6455227cc1f51c16387442b8e1489b3282427c825a878f0f1ca4483ad247d0eee6f383bb09b10ed61dc83b50cb513e679d84f887770eec70d452b8f561152283c7ab1696379c26cc30516462c6c592882d163112368af813686d70dac42b848d1ca511ae01a8fc907d200a410b435186a22c3cb348afe88b71d7c3d4445786ba379c21e83da8887387470a87e51be10f6e5978795167d0eee0a58d9283eb07d42f885ed169d0e766ef8de70a9207621cdc61d005201ca1c4ca5b15b2132456f435f923a244426188c686ab054c70d42bb85762eec1af8bf906963002184d55f183e1e0c3c38c1c85770eecacb8bba84c709bcb3542358f8a026a110c711067107c645793bf067106fe17485cf035501b603681aa81d310f420c40e385f612c4a37404f81c6013c6da40bf87724a22027c0e3002637e407180bf1a52013c0df4051a482438403c404f81d255d40718deb1916323c05f8d290b9245cc145806903e2107c6e48e07093e08f4920848503ae09bc41c88311076230440587b30f8616142bd910d04c6111430d823d00f20aec03d8009009e) (q (ReplayFast.packedGroup 6 0xd8e30e83630c710e6e9d88510825f024c6ea8d791b26388c097836b812637541468d7886c7013c2d5835b054e00b4061861d0dda4a2c10886f70336379c4d48eb90cf6397a1adc12500c615a4027802d199a18748ad932506a313941a6c4e326e218e219ec1471b250cd64de8562824b18a4b50833d005a187419a81250e8218e2092c04f005a3334092433585f20cd219ec04f0b5600b4666833d05f20bbc092d0c902490cf602785ab005a33343148335024a5a8486443358c3a0bf49f5829d0cbd0a9e02785d700590a9630e927f076a065423f424da6462a62123c2471c7e39cc0b48e56848f1d3c71b816b1c61085623c820d88ea1d62105c11b0eb100b6016804f04fe4e4430d82038cf219f470541e7876a1da429c41d989d22ef20bbc3190aed05d63c687c4824b114c05a411184fe4a2a074c0e90f32101a074cb490f2a2cca06bcfaf2002006a04ed5d11b2500b6074804f013a16ac9a1804f013a00b4074861d137a04440548125175a07342d680d71f0a0f4417281770c3a26f42d58ccd053a01cc3ee91b481af013c04e802d01d218744de968b022216ac7e080a9039204945d681cd079a035c12395fb17be242421e40d78b5a018c021861d011605dc87f8175258208c406b4175840218dc0f3817482ef1254adc417580c615a402190ff00660d348da4125808616ac6668176822303a430e89bd2d16013c04e85ab1f8200b403180430b5a33340b283d5088e0f3c05b844305ca093418e8217011657a40888f910736066445981250f3a1fca092c16514820d443d1865515ea16c475e4111809e018c2b485ab199a0d8c8af81e70d4503a6016809d01d20444092413b923a243426488c68223013c02185ab199a0cf405481a1009e082c03194b50b560b7417382eb042208348b482c30ad218a40888435027605d45d680cb0d3a1d3484f8677053a0a9c1f9417580c615a402785ab0b5a33348af80c90b4d04ee02782e7199a04ec5d686fc8277032410a875b01d9049602780b702ca2904016809d01d2010c2d582dd05d6080c8b481d9016e05943d5836302e903a601680630ad2013c04e85ab199a187409281a101d23cb42dd8083010a0714b0f841902760a945ef823108d6045424693ed20b61bdc1ad42a5808616ac666861d0c5218dc0bb8bad0dee141a09dc45b0f5230bc3b0811481d300b409280a90342013c021809d0b5633340748f79067a013c03185690c3a0dac5ef81110276093404383c926fe106421e847b054a406c4f9937109da0cd409c413b809e010c30e823108d64fb409d8bad0f050dae02780430b56333430e86290c6e05dc5d686f7060a17441dd40e9809e00b4021809d0b563334074833d82ee058a074c02d024a02a4031804f013a115c0888bdf01d2021c7c983c90832116c80d4111812a2eb447c82b7120903a602792c10b5a12540318569008616ac666861d011608c410b81ab0052103c074872902221fb419e8bad06ba376c6ef8d6706d64bd475d40e98c3a4fb409d847f0dee03a222bc02d009e010c04e85ab199a187431b81770dc1049601680630ad2013c021809d0b5618745208165016e024c20b870708ae4dfc20c843d0b76020caf38e0b024a156c59c4125809e33343d58729024a4dc222bc0b702ca2904016809d08ae3de40ecc61d0e0e013c20b80630ad2010c2d58ccd02ee114c25186f7215a076222bc02d010e013c05b8417012605945208043013a16ac666861d08ae18dc3f68f9702220d746ed90270d61115e016809d010e187405b8707009e105c0b28a41008616ac66687ab0de60bac221821729461ac415d839b204e376a221c0430b563334100817702e910f603185690086022c20c81fd01fe50ba1adc35b0a550f1e8488d8687670d746ed417780c615a404a90ff02ed05d6049806902ea114a190c8af0ac500b604e804f199a18749678bdf0b5600b40bb816284630064a0d40e987664dc2016c3c7009e02742d680bb016a024c0348bdf005a08c407484348463013c04e83c7017602d45ef802d175a187437b806901264b3c2d58ccd064210f427b811107d208c49b887e708f2106221ec04f0b5616b49f68351087a379cb068b4a887b418c2a14321809e02741e380bb016a2f7c0168bad0b5a10f4165cb2f056e2c0a016c0930c3a4b3c2d58ccd22be05ec9f484f702f204dc4578365003200b4165916904163f0418487a506aa0fcc57182b916010b2e10b832106320c243d2835507e60b2c6f343c78c3a013c666809d0b564b3c31485ad2d4205dc1098201016a024c034803301d327cc0744177812a05da1ced0971bb50d561aa8de686cb07c438683352ce61a4a191c44729ed0a961da8aca813b0c8c04e8f2d009e4a041b2804301060214a1c82a5175a3f1c1ce81cf0cb50e7604e83650106013c9408f2d008650e41528bad064602147e383d50cb50d96940861d259e0c8c04e8f2d009e333405d80b50b1e073c0e2809310fa22cc14c8f890fca2eb42e0843d07d21b02191c09d009e333430e92cf06464a0439a8729202e0d94021806301060214a1c821d26fe1064353802902490d9694087290e6a1874967804f199a02ec05a8bdf038a024c03488b30d4e16ec3d493250caa11e420f4363809e333405d80430fd90c8eb4581cf215202da07ccbbf17720d0c5e3409d81f2) (ReplayFast.packedGroup 6 0x16842dc90a901261f043d8801d1126068c229847d0595068e0d180bb1126092445a8283049e08648118065014e10dc79986068507224c8b688812932450c6108afa803b05d4016862900260d8c2218735067a187408a92cf009e22d439486a70b4216e40f890a901261f043d8966d247e0a0c229847d08f20074165c4570126086403283a2803b024c37585f91bb259d4032801d0176029408081cb18420d0a141c1750f520cf40ba966d009e00b400985a10b72068c2fd85f917860ae45b641758886045419e8337009e1874016862900260d8c96787c10b420c441658e0502ea30e438092891f6e0a0c98b85fd18121e5461442cb8622110c08a833d066e013c30e802d0c52004c1b192cf0f82168413f873105960c8661c8e0485970ee494482830042220494d90a50bfa582416543118886045419e861d005a18a4009836301264b3c3e086bb06220fa43a64311867a110c02785a104fe0f220bac3671dd614fc7764115822a0cf402785a10c3a05d4134915307aa11ac374844907a2005c014963e82eb0cf430e846b022a26f40278013005a168419a875f0eca0efc1908fd507a20bac18c8311063605d48918fd920861d620bac3d5039a05d2235c11508861874235879d066911ae22181150c3a0cd41d6928888af10dc38d4455a8e61bda21ec5530c5501d62ef80748187006406144078f1e18321dfc5a10a95048636e8120873713a48e440db902a036a1bac4e9080d0d962cc8724819b00f406642bd8d721622113c4232c9501860308226854f1b7cadd42a58a9e552a12ac4252a9d0626aee833482eb072470281751695045619e8115232a02d208ac04f067a16843148013005a0d8c30e80b504a249a408a857d04aa18e439781890892468c0f88dd91c0a371c6c283bf0656270a0c4c013005a013c19e80b5022a18742d0825124d222d43148363054a062405b42a584aa0a9a08ac33d009e02d4128861d054a04543af856308b61b44027833d0b4249a445a8629002600b41b186e721ce1ca47b18d48822b004c016804f067a02d42d082a50b72094493488b50c520d8c1b2875b115e045439a86a7054e568c8af82bc822b0a9408a87aa86cb04543d482a4857b032415e4115867a013c2d080b504a20a942dc9269116a18a4009802d06c6187437381150bf259b43b0875b0f361a9c9318659053a0bec25a8374822b0a9419e86e70dd6013c2d080b504a216e493488b50c52004c01683630c16172c08a82f70ec212d41b287290d4e0e6c8af83748737004c016804f067a168415285b9054f068c1534375a2d21254399847e822b09440218c2b022a02da1b2c61d067a013c2d082a50b7202d4375836524c61b9c009802d0346094493488b50c520d8c2b187130d4e0dd4153c2a71bb10dd6064852e854b004c016804f067a168405a8251087a183c15283751c0a112c0b18bad01d10dd67838e05187218b4042870125120e6c89182f706031a3c97f42a5867a013c2d080b504a210f430485cb002600b493480430c520d8c13f836121821cc42bb9369071a49fc8b6849506ea0a940f38455080e416c18044559e0e2ccc15b8b08887b0cf402785a10c3a10f422a88930c711156027833d016a168422186bb04a245bc3788fc705d20b9c5c9829d0bf21972221c04f067a1684940443d8b4209fc1e48360886b02548af83aa86cb0c8437b82f706c9101e06384a8879345bc7a8824f00350cde30e8336867b004c016833c86872ca458e8343165d0cf619e8dfe878f0c64afd41778c3a26f4054817687771a3434d874c8597079c16542fd85da0bf412d423b96ea08ec5c143b9a5120ee41db904087371d343808c3886cf15542a48ef686c7002c67c417787aa05dc1eb435b8d6e1cca182c163060907fe0ff8e7886b3575c23f433d8cf637e2153cdfd1b8e35ac1ac8d8482eb1ccc0ba41e79bf605246c241a39bb209c46e3418388fa1a9a061c47b018505d609a8bac825f05d4316412582c60742061c0ff096d00b60278629005a030cb5085c92cda1c0430e8fd7259e1684666812513ae1d7c10c860922de1aec98b96230d4d049630e85c91fae59b496785a122e63334944960f0f3a526429e824f043212ac8d540c3805a187402785a10c7100b631496a1005a04bc2248093016e1874097812500c615a401681830e5e1d040278ccd0d4e129c2708449004e47240f385330a1e51bc39d929d0e8e030c08a81c908aa3e9c0cfc33d06bd060e31496a1005a04bc2248093016e00b4027812f089200a40138125229e030c666861d26f21ba47c8836709c2144483486e900c615a402181cb0382060c86a942f0736048410e412f809e0494021802d018618a409782f305de0bc4005841721fe341465b8caf2bde067c14e8926825f04940318569009e00b4666861d025e068c3a0873b0e5e1d1c8ad90c90d4e0f5401480630086073428984731f9a1064043821d0c6e085a0d1c12f005a013c15381a30d6a02da0d1c12500c615a4027802d199a18741ea82550b5643240d142a7805a04bc153834d839a1452153c61d005a013c272812500c615a41a6412f86c60a9c097835a876b0ba40d5412f805a013c39d929d08aa030c7d383f3025d0d8e016812506c6013c2be8b790422187415380c306b61bdc8a783b51352015433d83c6876b376c6ef92f51bad)))) (q (q (ReplayFast.packedGroup 6 0x2a3a23dc981075f12841d7424d8dba0932238d3271ae911be410907088d7406c25884ef026d10de38784368673108c9f7859f1fea183a027c3390e1e013a22bd0cf10ea283a221ce35002638ca199ce450026390a118d629253e0324118916d066654ba21bc71107550d4e0a38e3909be0d4a20ec28702290f6e3e694c884a309448b641e380661a840f142a9851a0a546e9413991125702072d46f203617ba00ec01d0cfa007409c80e50cfa0072089d3731ba103967068673003b0394154801d002619b4717401d803a039415486290016004c1ed840700c615a408943db81ca02cc15483c980260ee63368e028553039415483518166508470042a98cea0392129c2b71815089620c85b50551044e21585a5044a4dfa072c3db003a3844072813f02261384aa94113827e0e7439e83cb0f4e1eac3ae876302260e7439e80131c1e02a46b682951c0e125415084fa81cb00747088c91191a0f6c1299379267e1cec6ed84812522361c0608351232a497c70591530af216b40728db486a31cec9488d8726f2004c70780a91ada0a546f58ddb1b9209c418cd49f2895094e1ed80131c1e0f2400e8e1107b6094c39e83cb0026383c6468319077210ac2d2937f095a17344f543199c0e37ac24280131c1e02a46b684671bf2015c24a803f25b2107441888371b0e20f43ea8bee84a702a46b682530632206c6fc43198026383c8ca831884a7381c0098e0f015235b414a8deb090a10dc24a825302c64852129cc91191a13b40bf9349256a4e6429a84ad0eba0d44705842b04a63f849bf860f0b8e3b2a1a8c01306a110de6f580131c1e02a46b68df904fb09f496c4113a32a044c872962e844b12b425385c70b9a40ac11289ea883b05541508e3b1625044e829817f292a021408943db803a384470694571c1a51547069457015235b46fc846100ae41546c383db06fa37e21edce0709ba00446e443d3881e195a1ccd0650ac50d4e19590c4803b022c00e8353232a0f4c1ed83991035101e336872287b7022c00e83d307660d4a1e9c3530116007470783c9a32a0ee63338e0a87330e645a643b3a32a19ec059866d1df90e6692191950e76554c1a681cb1f1e56421b3d2651c5d0d4e045801d06a614b4045801d06a60d9c97a835386a6022c00e8c8d1c2238247078c910732499409f81571b0e2b1c3d64399803a38240548e070a7637ac2428e0f1ada0a5424a836385422fa21a9c3530d0a0d4c045801d06c60d9e3368e2086c74bd41a9c08b1c1600741a8c6671c1d0d0e36987aa867b30c46c94337849e343a18cd1ed1c150c5600095b2849b1b6c20e421584a2182a045c08b042a37cc33a808b1bd6085612692f504290c462f683f4849b093470642cb862a0e6214dc5472831071e57081c680df0bcc178806f07d50936aa8944f025208546b6824d225e37e2141c91725b1093e3d583ad0f45093694b94568117093c126808b01663802127c283049e4a5c045824d28490a0e045866d049e093405a842326ee38aa127c08b283a093633a808a84971a245f64249a80a18f20f6c7ab03de1ea2045c08b1c1905f639f846e81df05f419880ee8117022ca27419d87220eca045c19d0846022c3328e0f26ee02d20cec08b042a07b469440c3833a4022045c431139e199404592971c1d022e6da8df9011602a4061408b9bf208541248db50942367c2a380c3011603d41428bd6818735b479e8dc8811710c4022805d0116030c3c48abd1f264d82061c431008a0174045824b0126100c30094c10066030c3ac424984f636d211dc3d90241085610a8e1e830312c417582f7030207de90291be81bb07dc06e422787061eaa110c431008a4d842c996192709085633a8e08841b1d444b085af080907fe113944d27dd07ce2d4863883e3101c1a98c168347053c70c41398cd604e20bbd5a10ed61c2c1d541758cd619f409cc0131c1d04565ea824c81af1aec1e480d68203332c7c440ef82aa04e2063c44d06a1013e1108f91012a0eaa016c23b178e0ac45d940138c521874027802d067a004c45a8363022a024c00e80c70e32110a063c01d067a0454016862900260d8c30e92cf0f82013c04988b501de031c0ff83d50bee110c1e98161061a0404599855d1de9040630e8161061a03a435d8072818f0cf4027802d0c52004c1b1811501de187400e80c7116a024c96787c10f6202a4221844b00e61aec21b871b2096079c0b183db1c09031e14d81f2803b0cf408a802d0c52004c1b1861d259e013c45a85a1003a26f40ba85b908861cd439487a10d4e031c827821508a5031e016862900260d8c0ba84430e520cf430e8115259e013c45a87350d4e007412483cd2056408c03280c7039e040423c845282eb0cf430e8115003a26f4027802d0c52004c1b18093259e1f043d885a102ee03bc1e88319063a115a077c33d077e013a00ec33d022a00b4314801306c6187496787c1009e22d42d0844302ea1cd439485b90d4e007402e825101de224ca4c871b014e02148ed820d08a503be19e8115005a18a400983630c3a4b3c3e0804f003a09440ba85a10152010c2218735116a1ca435385b903e242a4124966d247e1ea437585f9185659d4a1580f501de405c7968c21167a4cac56d90271dd90076016862900260d8c22181750e6a0cf430e8115259e013c45a87290d4e) (ReplayFast.packedGroup 6 0x76c5da804308da021c112823b23da52b402a8dcf0f9e22b413487c71bc21ffc13886e5091604242b241dbac0e17bc0ed4303a3da0c0c70e45efa3da175e3378e008ba337fc70e94531be1099604d81a104ca02c22e1c6671a5d17066dd91ed1b6516d60b48d8a84cb041413285b1886611b2132c2650697199c6b9426584ca199cb038dfe84cb47b412f8dba847747b46f84105820a026a070d0e3079100360a6848b107220dc3d987d5235a03840068265069609aa059d03b0ab9026e0598d6f0476026a149cded2ac60fd211dc0b31b4202bc29540b3852602cc11d45a7a15e126c834423b8ab608ec23645a58cd636aa11dcd610476366c2ad8433084e347497290e28477420c2ad40b3852602cc1b3823b1a3216946b8955b0b4d16962d285a7a97a35aa2d2c4e1021a00dc321845f00a643443dd87b90fa220f4954849f0a664ad429881c11abe42bc83484811d662fccb158d6684771ed411d8d2d060652f46934303a94a22b211dc5a526f2420c2368d25084e0c0c11d45a58cca34c20cecde92ab637ba005c00b03390e76005839c8b2b002c301432d80160cb22c7c00b2be516260058dda8aef002c64645698016383a2b1c00b1c1915860058e808abb002c694455b8016367a2aac00b1b0d153e0058dc88a97002c7084549801619fa2a2c00b0ac1150e0058f108a7f002c6aa453d80163bc2297c00b1e1514b60058e7e8a57002c703450780163c1227dc00b1e0513e60058e0889b3002c78644b780163c62256c00b1d0512ae0058f088953002c73e44a580163c52234c00b1de5110e0058eee8847002c6fc44078016355a1e6c00b1b690f260058dea8773002c70543b3801632421ccc00b1ad902ce0058d6d06ce34a4026846701650d9e057801c813734ac026846721a21ee47a2843f01350a4e14983398cce3692149c2930cce35cc18cc7b51a5d0b3e18c8d19059e35aa18cd1ed016b02d46934293815e0a4a167c05310510a4e149800b0cce39f2149c00b1ada382c005801d016a34a2059d0d10f723d14059809a8477190c69183cd1a4209c418c40eda61608ea059c2971b9100c61958dca801719b414983390062002c07695130cda02cc23482cf0026380a1a8c5a10b7103b623480ed059d0ce6234800b003a0b3c0098da8866712946ca42278e7a089a018c66d08d20b3c00980311be90b3e33a83510015037608480dc849b12142674031816600c433a84690016004ca0f8e0080c7018c212824d252e01141a391b8854b00748cf4293801611a40fb423398565304079422186e604f2018c03104420a4a018c00b054a00c411942a5ac323c8a141d18d05c2124498742258cce37fa110c00b232a0114234842500c6460c08d81f7803a02da08dc09303ee503a018c00b044a11a400e91b9016e460c9218063084a01140498031082208841d584ad23c2480c2e693832b2227cc08d90ab2a490896141822505270ecc0054283844a08ce059866d0cea3c02112c7971036002e33a800a83ff00dc843807a83ef10441128f7b2a49070e0868a768017070c059800b1c01070e23480130166002c1dc419589da0eaa05ac2450329002e234800b016902e69578c388017002c05c81c300d24094a0e41c3801650920c0c3a103a1002e005846901db004c203400b81da02e400593ef08464c842398469002602ec9f5818081db024c05c8469002601a49f5800b2b26070c02381f70b5a4524668846f26164a8420f84a71fea0d6c2f7829f25e60ea423480130cfa03b45a641c3817211a4ac9800b0cda070c009867b1c4e108c208932104660ce4acc829e838711a49f5809303fe12a205cc0b91be611a400980b90a59065601b92ca817319d41498d3105060a4c23480b90cea0a4c2348129032a4bd47244195852611a41f6866d054a0b3c09480b30666393465a84691a1219f47278195207e0b5c3af92ef094e070a152c4690252393401d82a5096e11a409490550cfa393a152c4690252393405983330076110c25b84dd007611a40948cb51a1219f42ca8e4f0b921d7cabe84f9090a153c373952726a90a4e149846900261c82149c293016611a41e44293852619b42348013101e35da149c29327d619b415284690176056c314800b08d2004c33d867d06ce389a149c66d08d2004c6f28469002619b49f582a50c52002c1f6945f25ea36a41498e20854b11a400982a50cda386401d846900260e62152c469002619b470c82a50cda11a400984aa854b136433684690026386401d8469002619ec33e8e271c5e0f2c39e83611b7e4a9c1529241047a542409f883b0f864df4b2f44d98cda13ec01d84d889f711a40098e1889b311a40098de502a60a9222cce3d1a350c6668d8d211a660a5c18c43cd828e346a1ccc459254d0a4eafe84d91e39070e0e187370e560a4a0e1c5190f461e9c18e81c2832b0b5c23984e1206e1d7c81f86e9032a1cdc1cc419588e641543af90e70f460f3435f9065032913e625385c9218d136627080930756187c1f280132b26129c1db91910eda41c414f933f04661afc09086092799132609f945c85271a9c8328292896f4f5c72444ab934636a20fbd3eb00d240d402380932292192492f840d22f250dcaea82eb05ee03dc0fb44a980d2564c04984e122f2194420f84a727d646f48c880bb0e824de440844a385a2)) (q (ReplayFast.packedGroup 6 0x76c21480b680c3025c058808d00c2467c2d88e2b0cde389a12fc5d117d20ab45cc41a3811a068c084808d0aca17a412f91b28bd3023471045d197020abc5f045658912122c76b41b5820606d403544b38282364204cc1510aa604242448098891b0f5422393fb0ebe11b429b853508f256d487a448787aa4fec81f43db82a22c22125c24b0476487c6f790c31bd1092e6c58c2d1b0906be139854e80d729d45b381af15b90186125806100d6025c1118df2852b2ddc716424b8ac601868cf8061012e088e33080b080c3025c058822300d654b40308ded0496154c08491a70ce637a46c18df7052a0f6a125c06b252e030e3378df080c3088c0308e17052e387a030c0610bdd01f62a3855309f50186111810900d6025c8cf848722ea292c364849708ea11dc239807d00c257640af81970476296a030d4ef085e042404b809500c2030c2b2828d1545030e7f4881f027901f60358223233e121c52591750d92125c23994ef08ee50cc06195d902be1594022842f149645d4139824b091a278c03e87d7050a23e4019448da7363eb470e80830bd1092e084854702da0a5c1ed8dfa8187025c0619433149645d4364849708e653bc23a84770d4a4c2c125848d027a05941938377103e1594139828d11622d7c0b68dfc890f37bc14b8dec888b42bc61d9068844717bc8cf822300d619846f9437d89c212cc81e4307abaa15ba111d19f0b62467c03583072c0e1984111837d1dc90c1e8cf806b2c0e19846f48c2d1bdd02661de886c80d7025c058806b01324a5c2ef848b02120fb424a8097088a14ac2b18423060e3cf42a74445886602de55d943301062e2415782b917ca2654603409980d602dc245803f02120f7471e84871c2a2e542a990fb223e47547c1883108821114004849f0131121e245803f021219bc70b8d8f0aa613f42768f831c5a127c88c40b7816e19bc2438e16816f385485d8e1c80d717bc03592970b62122c01f842307e220c47a2913d0a9d01ae0358097016e1744b038dff295a512a2e8d607091604243378e0106fa52b471688610bf501ae04b80b10cea01ac01f848b0bae19b42e88141093e1284a778d848baf38f46c545d18a8e5142035c6750b6219d40358e1f08d719bc70e406b891600fc1f680970cda04fc03585d1185a175a035c42929de01ac80d91f308d519d633b92970ce919de27c912f084519d62b1865f8cde0ee22d1cc2d1c05038602680e08b27109cab645598abe37da13bc75f04ed0f6e8d7922684ef09dcad6844d108a0f6c29a429589da1d7c92b4225aa2a37320dcc0190b25027e98591e8813713d42a9816503720ddc917408d812e089404d84f5044a027c3218097011a0a842ac85a3052a156c5da84952ac62f9421983388b83201c4344559813e08943328da686c70f749114225812e04141128643012e13d42a98495052a12241b142978912053c08491b104bf00043364225813e025c32f82970ab2041427a85a3176a206c2e0822523da097a336c10920290a5e3368665052d19b6841865e8cc310bc236465f813e467a2f7c0970161168e04b809f0161164e216961507fe164c2d1824b092e11dca534401a2be4c92076c421269603b4200443d89de13c49b8927e860f053c084803f0aa6121487992bb13ca20dc38b871f10ba0c1c21e40eb93c603ac2f7409f8342025c04f420d808e0832031d2c300c5183e22e923486ff4b0c1bf4607889a55c2233c4ef268d0d6e2368012868f02547f381411b16024c0b68d5e86331244b244205a8720812167c047068d09f623b835a813f027c082836708ce09f4a5e82ce84fb0c6487b827d1a4d119e082836708ce43dc2e1446786ce0c663da8d24859f0f2487b855c852f199c712426b87d21d2210fc9fb1ef24be205acfd10ed61c2c28840b38436453410f409f811a027c059916b0842278c5da82cf063102ce4f1810509ea190c059826b0bde37fc05780b48167278c059426b93c6190c05780eb016a37fa075c9e30c0d02ce05780b323da3892059c7b50cc234ba04fc01d0f6a1572007d2b310d621bc8ec87d3001e037a046c08d0c1e04146ca866d1b36368c26b83dd08ce213c6cb408d8cda146c3078467011a04146ca8d9b07ba01040598d1d009a490441c88310f663d146cb82970c2e075ca95826b013e1ebc26e84db01d502ce32f85b1016519b605990830cbf183c19c462b974653d45cc460f8c5602cc30780af020a197c24290f71a3e0104a5e92e507e23fe47af465f8cbe36c232dcdb1090a196a32fd03b1a49196e6d88dbb1a26347a324c66b1a6918f63338dba8c5702cc841860f816602bc307903b015e170a307c7b51a3d05be696816f1bdd180e6978e1d1bfe0ebe4c08489021a14ec1d740b38ab60f3400e80b28a0b0ea428244a3818207fa21fc24503fd099608484a2820b026c082852b1ade119c132843f0c1e278c6f682350c05183e082860d8cce385211ac04d046a1b3a303c047005e10849a584a72b1242ca301c5b11a5515668ca80b083b71564709410581360684082826503b602c2300c83710761f543e191fa8bf7157c9ea45ef884242cc023802f2696166c23984b10bb30bec2ec92c88b6b38147ae8e228acb371c6168dcc869707ac3ac4303932e266c26088d283b716c41a5960703b508ee0b685b483b7076c181822483b7) (q (ReplayFast.packedGroup 6 0x595c0b9435f8cde34ba146c0c302e6420c23580c302e6018423280af051a595c1af8dfb130221143e694291b950d7e061846500c210a421e8037021a556c1af443da41e0672214d55b19110a360308d2b188e310c0ce8d1b2cae1b54693417380c213e400e855d009a05cc29596930a9d05ce0618061003a15742bb84f908ca0ecc030810d006e44540b98555033b025493e83890c460c62066d03f05ae070422240c3819a0a346f980c3033a37a413b86731bed067621485b1033a3492214c061015e10e423640c3851a37cc06694bd01850f7ea5687b908e10d7e3c08d84851b203c146434b8d1e442a169cbad0df50a3614682d31a610a3606682d31a421e14146866f106234bc7a294bd1e92349a169c0cd01c302bc03040cd81c20a942ae4061811a03340308da8842b122416940cd8bde08548cf804500c20d2c4b68da506be467c10a834b0c3a45d404b806110362ed46328a4b0c3a12046398d971b3a365416683df00ae44f48c3823f1af657643e487cf007a03348d443ef8cde369a169c10d094501b62e4806d2755091e0868d3c842b01846cd8429048e187403080971b2e369414680b100c20d7c6d08485233e10cc94b8d9d08c2015c8c38f4910621f2487983ef108201042bc82d31b2a16f410a424786be01846d08485048e344c68e424780c210a404b843d1b3a44bc6d1844b048d10f6b03919e8853025c1a580b0882b025421e84f686bf02340308da9012e0d7c058410382061204263858c87a7556c6ce4389812a139c1d5435fa33e16c41a5835f00c2025c6d28389048f091c1e9438980c20d7c8cf8d7b08da10a41c443d38cf236aa1a5d19f0b620d2a1c4c0611b461b546ce435fa33e16c42738095075618741a5c061068f369c3378da4868b14a41e943298cae103c996430784960582154c94b056a25d2125c61d1ec20e3c31c41118c3a0c4408887e281cf0ba486b81aa80c317bc0308661233d01860738061011a364471e8df484771cec28a82a924c5065e23a81f2816f004c2be873b08da0fdc28c4081853a48fa03fc6c30ad616da030c06101ce025c03f815f2bb202dc04081970161076e2948758832f004c30e81db085e24245aa4081812e039c0cb80b700fe57640af80610102046411d810914b502060408012836b069452d81b515ad02de04b8061016e092c05842ad8b3a3ec41da86f0816f17bc1838061012e039c05b82472c5a01fcaec815f055a3d841ad8345010e03a40fa8e650d523c82183c061012e039c05b82472c5a01fcaec815f0c3a18e405882ad892a004c30e835b2c0e021441587590a5256e41d5424780260ab4009846d0ebe05a439e87350c3a02c43af96072902123435087a90de60bac80290a082d3187432b86390f4e1e8c2fa831d104502de03f849500c2004c04b80b702d2091c156c5b10161091e030807f06b6025c07381972bb2057c009861d2c5a091cb038085010e0c441c481f51cc5091e04b80e7032e57640af8119048d05a6030835b0026187431c82ad0b6205a2156c0610c3a004c31c928b00fe02dc1ad8097092a58b41af80b104260804b03808506520d2a05bc0970162018405b824b8b62004a123c23b071108d62d0863702db46341ae41698232025c073819700fe1254aec815f00c218742ff85f504960e2432c844102d205b4123828b046a34e2125c09701ce065c24a85ff071205a40b68247055a398205bc0b701ce01fc24a95d902be018430e824b082a0d1c39480130c3a52ec279847929de52044498306882b025c07381972bb2057c08c823b0712296c56c93cf098e01aa125c09701ce01fc03080130c3a4a2c31c835f042616641008329049602c2194c0e7092a57640af832884970eac125882b0d021d6c279847d00664bf4b4a890a849753bc20a9380816f025c030861d27221cf413f863906be02c403f9297016e039c125435f81ce01fc24a95d902be018430e863f068f0eac194d56312190c4641586812511050e0a18d9280ff01fc2f74297884e52e212ac61d0756181c28494ab06b501fe030801300fe0206217835a80ff018400980e7012e01fc2d88449126602040ae848720d2089c22293c50bee0d7c4ef81b111b1020630e87472746472c31c827f0f9501fe030861d0026039c04b819700fe057412a822707aa17dc04083ab0b62138c25784e50c3a58b414b86390a120c1e30c835a852f0a5c41542278afa1cec1544081920a0d1c495407f80c2004c12a85b10c3a4e8c13f80130e8e18e49e3882b0d021dbc236807f010a02041548383044e232c35e86f3075616dc17583068553145428c8ac108ea126214bc76f0c0e0bd47d64255ac0e004a0d1c3291089039e2f7806103460a5c04a808d01ce15945da81950c2232a46538dbf1ba609542418e0281cf068c14b808d0ad2388407385a283470a5c0d1808d1a66203c6fa41a3852e02346fa82970552068c01f808d052e0aa42b284ed1c32581c70187d921e50aa62e884e7052e02541d586110aca16c4b03808d1bea0424046848b007e0aa47018dd31c4e0ef4138800d08c2015c18888088ba30a5c030808d272637922b2c08d0ad107ce9a281f3092d0a5e2f780610c3a02541d584e709de135422580610026076c05b8297029e37bc156c03f2461076e8ba8a4b0b52125a05bc49500c2004c04b81092ac6) (ReplayFast.packedGroup 6 0xeac18482ef22be0d541828de681030044009861d08da038c04085ff03da18e2040c0110c3a066c7b086390e7a0a0404b806100221874009805709ea038ca5e8081033618e418f873d0eb6071c0bf91db01ea568c092417f81c60184008801308da025c30e805709ea125405794bd01ca066c0d585fd116a18e439a873d01021d6c96787590376405c353873302fe11fa0cdc05709ea1254008801300c202bc07194bd01ca025c30e846d0bea06aa072c2fb1996510a071c0110c3a025c072863904620044009861d01ca18e439a873d00c211b4057843900ae13d404b819b092a004c23680af087205e430e86390e6a1ca439e92cf199a07bc32c81ab05d2077c114946f01c60b7410e8479002e46d20f7c31f087212542ea840f03de1d640e581bb1f121a9c23382d282f3004c236966d0f52103c0b7c1cf0eb103960308011002611b4057843900ae13d424a80970af205e43ad82610f361af495186f325160bac17282e901ca16dc35084b125c2012c32d816f1a5e01446f8416f89ea558c11f816f0a7618aa072c61d259e3334100821326e203940d58027003e103c1ac4261812e0044030801308da02bc0bc843900ae13d424a826125164e4439a819b27224a2c30e92cf006a148c20a8163175a0a4c32c81ab05d2077c8c54293863e175420781ef0eb23e2437d42618eb6187431b87ab079607240e781cd0eb2406c4578135175a04ec17183aa82f318740b480e18462020619a87a880af015c04081790022004c30e80e1052e018405784951bf6459c94482f705ce12d47a881bf823a1d6202bc08102f20044009861d01c20a5c02b86390af237ec8c38831037d03860bc808101c209841ab413382c602541d581330065090624a8db72ac634ac1208b9a82f3015c04084950022004c030846d015e05e4149873d03da0cf47f8417f863e17f42e281ef02fe058c169433d8022187404b86370bea573c0d58ccb02290a4e009846d0c3a4a2c31c85ff068505e602b80610022004c057846d012e10e40bc873d0e6a066a0bcc0610022015c04b928b02f20a020dfcdb71bda010414941798026187431c846d015e10e41e587ab0d7a16dc0df86f280af020400880130c3a018404b817901c20cf414b8dfb00ae0f7c89e87c910822b0c70943df9d5a438c6a3433d8102038419e83579da6203c6ac433d8022020404b806102f2098633c8e1a84ab19e404e4183812a058c22a8bad1242240448e88fd11ea1e1ca2040e1802203840094179892a004c30e846d015e05e445a88f70b420efc31c873503da060c12a83aa83074b3c0bf8163030507b63cd85f92cd9060e967817f175a13cc23c87591996073c0d581ed0bfa1bea0bcc013015e11b424a8439199a05e439a87290e7a004c057861d0462060c8da8255812a058c5d695b883074b3c0bf8163030508c639a861d0f361bcc91f96731dd1060e967817f175a13cc23c946f0eb206ac0e78f8903da1bea0bfd15f09de0bcc0dd92fe82f3333424a861d251618e40b4827f0b56084c1088201115e1d6c072809502c62eb4490890111fa24341a78b2681cb4b3c1d580e50356104c01983eb0305020600880130c3a018404b846d02f20674040817f0c261cbc1408f610bea08c4b36417f8c3a004c0ce80af08da10e40bf87410335089e2e78606833718741408f6100fe16dc0d586a101c505fe30e819d0c25020603080110c3a004c057846d012e05fc0e5819b084e168431c872f0a1e143412a8f6b002e089c3ac84b505ee0bec3b7808083370044009806102fe072c057846d0c3a10e4b16819b0e5e143c130875884633f5c3b7419b802258b4030801308da02bc21c817f039a18741c4819d0462066c13b4231a516187431c8213259e0eac063860708260faa0bfc011002618741c48061033a02bc236809702fe1cbc0c482310b42095400b8029044e3e9c13bc2771bcd095630e92cf0756459430384e30a120bcc0dd85f925fd08c604b8011002618741c48061033a05fc3978189015e11b421c962d199a09546f3823104ef0dac19e8e2284631874967823122b50956b16843904323e9c118c1bb04a905fe28a863902fe1462113d16f20bd086630e92cf2c5a08647d380c70755086630e92cf087258b46668fa722b50676626874702b6145431c817f89c64f620bcc0610022004c23680af0c3a4b3c04b82270afa1cec5bc815b039a072c0b482810f561d6c3b085a10b560824379843905ca0ba40639371053a493c8da847306060ac4157894a822751cc1ab83aa81df1224060843e818705fc0bc80ef043208c2008c27701860a3408980612106004421e819d1c4a363c700824507be07a470b43df812e0f7a13bc0c3051a018484180af1a62004633982770226030c030828d015e10f49728441033a381470d8d9308c213740088dd484ef044c21e82770cde37fa220c061022610f438186730cde38a221ec0c32cae0a320cec09502fe228c27692b50c4a40e408394ff033a0a9600c80ed239908562aa852b065a08520b9c68f2965044e0b98e1f054a05cc21e8465009a38044c088450f9a044a21ec0c32cae05cc2b142a582e60a9403080af1a610a960b982a50a7d0a360308367227d05ce0b980c321060a3423544298ce634d2146c429087a4b9414684d708ca00443378dce887b03840b944298186))))) (q (q (q (ReplayFast.packedGroup 6 0x73c07184950eb204042e590d71ec218e41c283d11fb24172080c01100261d6424f94bd08961874b36865903b60a2c1d5813b2ad6079a071c44521a901fe04b8061002200d40138081002652f4057844b0c3a038c31c8101092a01fc5d6809d077e1d0c61c8fa7009205e40378ccb0a4e01ca03fc061002200d404b80270102040424a80e3002602bc236861d01d201fc0bc8ccb022217f40d54111a9321bea03fc09700c2004401a80270102004ca5e844b0c3a48fcb39916700fe3bec6ec8e5b165a3b22080c44b0c3a0f9c0ce84451f4e43546f381c5033d038e00980af08da18742fa966d0cb23f5c071849502f2332c14e40e3802611b42fa966d0c3a0f9c0ce80db20d23e9c11a8de68103187402bc75f066a116a013c011006a112c0138111023a0044009861d022218e47b08027092a018401a846d015e10e4040844b00ae073c1c281db175a04ec8da4057802204440138495006a018430e801308da02bc21c80810ed2025c02b844b01c605e4665810102fe02747de8551090a0a7412f417f81d2191a0bcc1d11eee1d62071c011004e018401a8013015e11b421c805708960d5c12a80e28223009c24a803500c2004430e801308da02bc21c80810eca025c02b92cf0222072c0e681db0eb246d4253840f1f4e19640d58e2905e208a49b88951280a3512088c027092a00d403080110c3a004c23680af087202043b2809700ae112c9678111039e076c3ac91b5094e103c09d858d0cb206ac04e8fe305e215444a893711a8504460138495006a0184008861d002611b4057843901021d9402b844b022218dc3618fc902f2060c0bf809d1f7a1544ab2848504a505fe074817f1c51060ea57861d04b24ebc6668391102a01ca0bfc6fb0caa2bd20bcc027006a0184008861d002611b4057843901021d9402b81111f9218dca5784950ed2112c96780e3013a3e9c1d581db2bd607646658f891a862e82088c027092a01840088035002602bc236843900ae112c94590b702222bbc092809d0aa218b2092c2b9265104460138061002200d400980af08da10e402b844b06ae038c5d6809d04fe1b8c12040e381d2386a013c03500c2004430e801308da02bc21c80810eca4b3c04b83e7033a009c0718f610c720a043a08ccd0222070428790d50736103c35382f10355044603080110c3a004c1f3846d01021da404b8057088a4354a3781c9038a0a74066cfa70199038e03080110c3a004c0ce803507ce02bc236843900ae038c0e581c1039a43547d3881307e6472c31b811481c70044009861d006a0f9c00b801f00c211b4057843901021da404b805720d211143a0863721aa4b84a3785b70a4607240e2829d043203361b583028103195c194840f092a1d640e2853680af03343af849502f100d6008861d012e020401a805701c6044426986388223004c30e82970559038e30e923f2cda59cc2f986391dd23d4202bc01106b60204071881700c200440098035015e187414b805709ea125404b81110c3a03940e581ab0eb2435cad1811d8496058a088c0130c3a0a5c27a849502220c7caee89bd0d3a01dc25780952b6e02747de848514321e1c50a4111802602bc30e8297092a03940d590d70c724a2405f812481c7004430e8097066a004400980350c3a020414b80110c3a459c190407f8026187431c8f61015e062201ac08100ae13d400880130c3a0184b16803500fe3d8431c811125120bd41738fd70bb60eec13f825701c5044600880130c3a015c27a80812c5a00d403f86391ec2018404b923f2ce652041dd827f1fd6038e057843900ea180a03fc61d0fc6044441586810622079403b928b042208240c1403580220204b16805709ea1254009861d00c202bc07180350c724a2417b82e7023a01fc1258fd925fd01fe008861d0026038c04080350c724a2417b8061015e0b9c08e831f017e074201ac0e300c2004400980af010258b402b84f5092a1874967817f25161c0494480bf063e1b0c17b82ef05ce3f5c410811d0b9e01fc353803503a258240dd417f81c601840088013015e0204b16805709ea125430e90b7037e05fc0e38163012a0eac03b84ef0335071e008805709ea02040718061002602bcb1684950c3a09fc9e3876f05ee0b9c7eb811d0b9e0c042db41bf8c6e1874aee89bd278e01dcb3b81e504fe060a0bfd62d02fe0a0431b861d259e079466685ab0422060c1d5807705de0edc8af82d282ff18dc40b827f072a4f1c36582df05ce1dba071c08101c6015c27a817f1fb2004430e80132ce648fc03080af2c5a125404b829d03370bdc17384b1037d05fe0718011247e05fc7b0861d002659cc03080af012e06267f4829d05ee0b9c08e867082ff038c008861d0026195cb39923f00c202bc02b84f5259e025c31b807f006a148c20a818902c60cd40bf418981c60044040861d00c2025c39881c70312066a0e3c0110c3a004c96780e30cae01fc31b8061015e00d4291873126e259cc91f80812c5a015c27a8495012e0e3414e82f705ce208408e81bb842e3dac23c87588337187400980af2ce648fc0bfcfe9053a049617b82e72289038e00880130c3a18e432b85cf012e015c27a80812c5a038c2db868f2ce648fc24a829d05ee0b9c25894ef037d038e30e8639251659cc91f92cf03ca16ac108820904fe060c40f8335053a) (ReplayFast.packedGroup 6 0x152c39f90f12396066209bc04507fe10c41014133808a0ffc218893703ee4b0c02e80930266443c86a91cd006608bc14f8013057e04dc33c86730a8504de6a784a4823b04742ad4133808a0ffc218930f126e07dc961805d012612d430c86d72cba1af439f85112baa15bc864411d82821552089c2b1057229e2083c6670ac1040e9c38a44820318a404540fd8aa6042401e848908ad03d61a4834f154903ae0088013001d03a625095210785039e69580e501560044321800e81cb00446b740e3875639dc062853081bf1a7427580c501fa14c2062c4eb0e120eaa05ec6a10c4e2d5204dc75b2901020604a8400801f003c1cc406f89162b12026c3410656044c531400f8a5601bc2b48081001e02ec8ca802580fe15a2007c55b018a122407185690792037c2aa803f0212053c2a785530c52003c0c784ed009a0ee496c8c4924624aec27e89e5106e136c0129078809b037c2aa809b272a0f3413f804d2182088409b409b81be155401f8109029e200440187d3106a1fbc4d290eb26b602f42bc854b026e026c9a0400f8792153c27c8109007e003a071c3c923fe157206fc14f12ee21d491440c5811a156c05d8589077a05442b48165091204240628495019b465403f40c594d20c8c59840c3a71a41b4920406f8a5601bc046409d8cca15a2037c06f013a15a400e855d04fe03141e4914926160f648b58047076615dc066817b02aa037c211843b2ab613e427680c281bf011c8a485ad04fe01a4aab88b308de4a842ab9368819b155410a9603048a1f541dc87bf2aae43440298422818b00dc244810d248220c441b883b0faa1f0cb0185550a9e535c27c9053260a462204ec01d0aba15a41e6823d021a153c91e939480df01bc046c569010319942b1406f8b12007403785690a5615741ce810d091200dc040854f0c2e0a3c138808d0846014cb0080978fa21ffc90680de811b011c2b4955700fd020600e855d0a5612240869201079101fe33383b880df15a41e6801d0aba16242a781d704ea00e411e939505a23e82030c431204101362d08250804f187496782cc803f07647b040179a3e0a44697401180c213d400f804d002e0a34008808d004e36fc0758dd3018a380a013c08d0022009c00f4061803e013400b828d0022023470c96571c06556c86895ab1c41009e45c8dd2803f0a340308011011a02bc6994017802202346fa808d002215a403080af101e34ca008c011002e004c0138097210604ec30e801321060d6c21086390b52039c3794017804e0044009861d00c2025c03f835b210602bc210801f02220394037801701023d84202968f002e004c1ad9083015e02042028f61089618742108111019a448c1c28fa703e6027423980f4810316b431b83f704b2040c4a881cf01010336227810700260d6c21080af210618749679379215e123c1fb837d1ec20a0463e877d0caa033497595ed20861de40e840cd889e14cc0e481c5019901be225861d00260d6c0578c5900de047430e8c5922f2065c1ad8013015e01bc7b0861d18b22d548bc844b0842420c8a4825901c60eec5d6948103ea14a40ed8ba1039e03a4a028d5c81c7004c0578259070a038c98f8249174101be00984210c3a4b3c1fd806f29250396008861d002601fc013908306b61084088801f00c20c4407281011ec2072cb47810282231a6c38094808203004403080e50396004c013835b084218748bc813302210396008801f0026009c1ad842100fe420c30e8311012e039400b8095024a10147d3878901ea027404a874704ed0396008807f003e004c013835b0842420c30e83111ec2040403080af22f2181c37f8133032e10143ac80e5003207142ed8135297504ce0088013004e420c1ad8421003e18748bc807f06223d84014c7470a124524140401f8022187404b805700fe004439d873d0026009c1ad842100c2187401481cb02223dac8bc801f002e04ca088c6ff032e1d62014c07f00221cec39e8013004e0d6c210861d02a602540148789175a03d608889128053040c07a802882a701fc008873b004e18748bc81970022025c013807f00c2004c057816d06b6108430e91790dfe1cec39e9083229209645d08d431a7e054c0fa860282db004c1ad84210c3a45e437f87350e521cf484192cf0b5a165c31b83fb07ee20ac340825900de2e8418f915f1a7e427c0b641638c3a167c0b1407f804e004430e8013259e018404b928b0c7254ec2d6835b015e10841fd83f7216e20ac340816f089e040c4a885110396073c03f8d4282df45e4037870b2b161dbc37f816f0f5500a604a8029002e007c0998bad2b6d058e415868100ed04ee118962c820716340818a150996237a081c103098a23ba092c31f0669044648e84bf1221040639c8817247d038e0c0875881030ae4154407f9472049201ac6c52c8d009e00880130c3a025c01a846d004e01fc2fc85ff242e18e41da8f5080ff004c236962d0ebe08c40b440278022004c030803508da02bc225861d011a025c013808100fe072c0e680e3092a058c1df824b0bea59b40ed83ab1f4e37046ea88b91a69038e00981cd0382072c2ef846d0a36187431481a109ea0f9c0ce90d51f4e0fcc07186390a1e16342a2887f113a1522071c5a110260a0408a407f812e01840088035004e020400994bd08da187403f89bd0392)) (q (ReplayFast.packedGroup 6 0x16608e804100b204dc2c18f6f107250440aa4059823a010401e805902fe041487988390f6601fa02cc18b030201640728009090a154c8798133106e112c7b890cf0311016630e818b071238f40c4403d81fe52f408e8059007a053a06ec66f026d033604e817a816752f407f409d8cf205ba04cc10502fd01fe9ca815480fb420c07f405b826e19cc0b74059acae03fa01ec17b047e160401e848b07ea20e43fd826302a90026083819321f6001e250845d090a14ec26b8831106e20f4425885d1ee20f0c204860f0a4a133412684ff000e002402c805b074a1be4355830f136e0f8440e85670d0d018e26b83152555000e0a290f900064aaa02fc46d01fd010e09b800d8cde05ea002c07f03ee010c1e48129000a003c006858927260372021c07f000a15a402180cd0ac5010e04e800580fe017c0fb80130252163c1e480050766158c1e6810904f6010c94b837f26160f6429580fd0aaa022ca91828508e60484975934525a9010e1dc801300f9001600985630202004c2b1807f03ee153c0848085076604a41e480450b1e017c240809300ba41f42a6930b07b214ac2a980050aaa13b4a91818f2a4a127c23981210516125c36680430c2a099c909832703a65024a17821c800b017c24081f70342433c22b887310d600143d98f412422198c88b40438b82133a012c505290900362ae819d068207dc02f805d01320f3420b8043001a04a41e490350d660094031408d850e02ca031c48f012606841d9814d011a41f483283890261009602e80632306109408d400d879a00341e481f700ba0d0435980130049003602f8481007e004c2b4854f0c2e0a3c084800d07e106ae138854e813314ac07580990ac506760ce807e833f024c1f3419d8682079402f8e6d050209e41a081a105a209941de8323176d066e99f800e80ff068405d405f83ee017c03f8199802604a41e44011802218ba0c9c01118d5062e0088d60831300446af41838022359a0c0c0111ad505fe0088d7682f700446b94179802234620b7c0111af105b60088c6c82ab00446b2414f802235a209bc0111ae904ce0088d70823b00446b141078022319a07fc011073103de0088c6880ff01fc2a740838abe501a03fc569010601fa06ece3d0aa9020e0fb8083079a15a4147861700be0f24094801d0ab6003c2d080610e764cfc9a7915329c213e41b0826d027e151c2c4803f0212122c04b87eb28f5018603085688107003c0fb805f079204a42b4808309f24cfc030408384de017c1e4939510021fdc40187df0fa607dc094801d0ab619ac2a5873b010629142aa408383ca07dc02f83c9025200742ad926d0b1220442bc80dc80c319ac2a5400f8022003a02fc08300be01841dc4085835e158a041c05f229201f6337856280bf01141ff80f70106017c0fb8431084a02140c7807c810b004407b8431001e004c5ce8285008a021407f82e9026e045207fc01103ee03dc00e805f001e004c5ce8285084a011402e809301fe04740af8b07160a12f425d8a5f29a22c3203ec011001e004c00e84b5050a2e7432f852d0a7a14bc03e91dc8107004407b800f008a020c20240ffa39a078c821408383ee004c1428b9d00ba029c14c80450126530401996670862109404291cd0026022c299844d062e3de408a405f8022041c0fb80f7001e004c07f8285173a020c17d8045003a4c3ca60805f023a057c2bd410783ee03fc17580450266041c21881378de61af42024133808a3e4c043840281070214041810785fe0bec17b82eb258601140498233080503fe00880f7001e03fc0fb92c305fe0dd40228405041e43ba07fd149011503ee38893c081ef07dc961804501264c3c1ff8431020e0bfc07b80fb206a45242cd90c901fe45e48328375011503fe0fb808b05fe0bec17b82eb026503ee17581f7003a0bdc1eb80452cba0bec17f92c301f604cc3b88c39026e129207dc1f705f60114049801301f6530407f90d5011503ee17d8093298203ea07bc14f002607dc961809301ee0afc04540f7820e0bdc0fb814f009e004c98780f702aa194c0458191207905560fb810705d6007417b83cf00260bfc961809307560e2427284e325f60a24141815d001503de0fb82eb003a0bdc1e7801300ba024c053818b01ee0a1c0ae822b0015053e08382ff05f60bdc175930f03ee4b0c0aa808b026748141854107808a24dc98781f72586017408382f90266053c04581558e764d620a7c04507fe10c4b2e81f7126e01749878107026612d4173801d041504ce17a80930a9a1384979819322f214e42b691cd208600cc34e94c12292189a098c55b084613e48e18554820f01141ff8431040604cc2c48937261e07dc961801d0126053c0838155096a0664273846702da452439d85970b520a0c28b81312a020aec8dd840c82db07dc00e808b02ab063c0a9c4e1217d041e0a78937261e07dc049810709c240fc99f80df2a3a45e2083c107011624dc02283ff0862110c009866708d1041e49b84b50266054c2c483bd008a0ffc218801d020d054e02283ff086200740a981078952022c009810682a701141ff8431126e4c3c00e815502a6151c25586190d7a1bcc1748fad181a16fc26c801301150556827950b079d054e6058c0f097612f460a928f1565053e02283ff0862186a09bc667096d04ce0998137003a) (q (ReplayFast.packedGroup 6 0x18e47b0818d0032011c1408f6104960de49db80910269039e01383fb07d503960cb840481c302b40bc40dd85ae15fc236873f081e590a066c48117b102be39d800d9a3a0014236842d001a349201fcb551e49003668e8005007e039ca5e81791a4e117c2a98485015e02cc69695231a36433c0a284dd001a21ac9558645225502ce2428553188a3104003806321e605440208d2306c2347a057c55328e900fe68e800508da192475f83ed1a3a0014a5e803f0b3a17fc05782f30d4a0b94821811f2a1d02be2ce85910b4234749738511002210341d58d211a3e11cc319810904de046404eca99152e12fc54e403f9a3a001427a83ed297a18e4a7286410d061844226861f090209b428a813f020a310c6938d2108be0424147803f012e218c44c809d0eaa19342de80af17821eac7cc86df09a21284696952308b102be1d683830f3e3eec304409d9d7e1e9c3d1838315c24e8430285f90dd61b9c140815d0e6608dca53409982b2013a04ac4ed031e40c2048c0a5247d023e931845281130b3c07640878492593a03fc42100d2011c08d90b280fb1eec3e8897680e701c408c406da7d6513202fc45d01d1016e1db807680b34f0419f83b1014d015e3c89394808b068408c4043a80a2dc415b8b828023024c004400d811e13741b140098012017c0bf400981fe11b40088009029e41cc07f4009801204dc0068045008605e2022c04501ca00440c5805723ea060202bc009026e02cc00640118012016c0aa80ff0022015c4f1814f015e05e402280e5001204dc0488615297a06049208c13106e04cc3ea90552c06062202bc17b01ba002602f817f0c3a03fc02280e500ae053c004806d030201cc225805880e7004402f817f001205541df81830c3a168431c804503121154039818b060e0ef4a308335024a1d7c1ea40738022017c0bf8009077e060c02280e50296137430e80ff0b4218e438a8057029e02bc03f400980be05fc30e801102f601f40aa80871ec209fc0c18009031211541958073075602242f6894680e7004402f817f010e3d8413f8045001201f430e863902f6025404c805f02fe187431c8705089e00447b0827f030606240b680f708aa1a9c0398479026603fc0aa832b008a03940a5812b031602bc0bc824516fa2ba45bd81c10a3e2d6204ac61d077652ec3af80e08013004402f817f010e18740b680f702f6015c0a7804501ca025422583ab026602648af8ccd0012060204cc05f02fe187431c87350139021e02f817f0c3a004407b816d0b3216ac21a80110af2017c0bf8155008a039402b814f0312021c945827f03060cac2f14087808a039402b814f031213742bc8715013101fe231817880fb004407f805f02fe187403e864b00fe06a423680871f9501fe008805f02fe01fc02280e500ae053c066873d03061cd430e80f702da33340408b2d031102660a4877e80ff187494582090c7101f602b80450929015e02f817f0c3a03fc02280112c42278c5da91490b5a0cbc0c0817b02f218e409d81112246015c03e85eb00fe28244108ff31fb6097461a813280ff09145d3407d808a017c0bf861d002216b48a48089032e0eaa02bc04500be05fc30e80ff002216b431c832f2292278cb108111224604ec072853b00ae04ca02fc05f0cce05ea02fc64301fe0114072815505420a3c02f8179086602bc0c5855317cd017e00880ff02aa185c048804501ca278c0a783dd00e249044188835107a535c09980b1297a060422f9011108e127c26e92b50311011627a809900fe011403e817902f60604aad813300be037203fc07d030201fc09984a1008a05ec07f801101ee05b4057818b0a8e040407e81070cde19e409b816f0c3a1cec0638a1f0755041e25784b50d1e0bac379410180fe04cc07f80af0316151c2368087008a05ec03e818100fe04cc250866f0be204dc4ab8b9f0c3a1ab207ec07f026603fc057818b0a8e01140bd801101ee05b43378679026e05bc30e873b018e28d41d5407f80be04dc022800c80bf01f4022861d00be0c5c2be407d80be03fc022817b002211b4b03842102f2053c01b810d091601f405890b925221eec0c487d1106619bc5f983f5026e060c2bc85b880fb0434022817b0e7604dcb288f7280f327ec9e291ca80bf0334022c0ff0022278c0a7804302f248ec086883b0f8652f48a38180808716c407f403d8a260e1c2884011807a060402f817b008604cc25080ff0022053c08e823f00f2292c21790df008a1e245c592950352309c2f28c2480f3017c0bd811d008604cc01e818102f2068c4c0405f802201f40a7404381fe00440a7908302f6010c333817e808703fc008814f008619840bc404380be427402186690199017e02f80e5020a05fc07f8011029e420c0bd828101ba2de404e405f8912060c008814f01fe03f4057817900be01fc09b405f823a00f40c0805300f21eec82480390022053c07f908302f651c433c817f02de112c02f875f031205a426e814b227103f607f80110446053a03fc66f210605ea02cc0090265004608e80fd02f200f40c08011243a04da008c07f0c3a00f40c080fd02f2014c02c811d00f201443dc80e5107a0e244c0818902660f9c9bc81550502004422a8587030503f607f80af00b101fe0bf811d008200f40c080ff020a43cc333883b02f61f0c2d88f5902f1) (ReplayFast.packedGroup 6 0x2a403c8049003620843b68c391d1e19bc74640918022138483484450e7e038a03ac01100ea02440058449015e01bc0018da70cde3694a5e80b3a8ee3672057c0110a060022048c009015e04a40488008815f00240098091815a368a03ac00900ea13ec0568e8480eb002c6d0406f81560022035c1b5034a01ac0d881b314e1018e0a0807480bf594c20c841b185e173c18c401995a21794569400d8d761bca001c009003200346968003015e34d402f8d2b1f524bbc03780911a49017e0318d1d001a34b42a08019023212240848ac48007017c05b80b31a36348c00182871a623484139800d1a5a157400c80ad2b7e347439b83bd0a8e00645e98bc721023f0454c80d9177102de6918003050e34c46908273001a34b469580631a3a05942a083da8167348c00182871a623484139800d1a5a157409184df01820cac0a3812d0fc21ecc71c8d3308aa2bfc056815c8163135c073406f9a3a006408c81090a8e01ba031c0ad0ab9006600c8062813752ec04d90cc80330064692855d2106000c1af8d30815f000c3398d308123157468d800d1a5a002423680ad0842347405b809080331574004800d1a5a000c698866f1a5e164c0568d2728a63472006c00b1a3a001400c800d1a56018c057866f1a5e52f46318428815f00640068d2b0016347400280631a4209cc00480030ce619bc2368d351a5e03742bf875f050e17e43d490810229018e031801881271a2ca7e4087831e0b02006c00b1a3a017c2a9800d09ea002400c8041012a018e3328d3280bf10a400c404182be04640848a6a807f02f482140358232472c1c78114803334c4001c55d00021574001805e801b002c1b440038006002c68e844b1a361874967801118860eac2248d2b0aa60514006846d0ebe1b44916816901f618dc39e8d21060e4ccc69140038006005e05680088007003405880191a4a114c68e861d259e00046218d2d0a8e000c2368b790afa06f435a843927ee42dc68d824902d62d741d0927125c22e7c54190c909861af45d340038a8e310c26a861d259e34ac24280031a3613c427780171a46054491880630082349c68f8ccd26e2045a00bd39104fe005a006c001054634ba000d4bd0001001e04983aa800300246938c45188202b468e80871a56154c0068d2d09ae420c6928485000e02cc87987150002461427f400d802200241f280ad1a3a021c69585531886311c8418d25090a0034699861d08a6112c5aa803f006a346c7f08145060e2d0a006c0871a5600248418d25015a34742a9800d0e2a4aea043cc47188600243e08d33015a02bc324400f8206043c08e800909ea003c05581250bbe45ac0058119010d049627a800f0842047e3338e02823b091403d87bb106649043338df4823713d42a981092ac62b12082c093032a1944a9241038016199c6d441018ebe416412e865d08a2188c8e6839e8017002c004406d89c201b407140a989c2038c213806d81be02f4036408d89c240dc857847323f901b6821837d05ee1db2005c0ad001602a4030400b815a02a40078187207a002c0e68a1d20d1002e05480ad001e13849cc8187011a16240d5903d115e01b4140800b1cda023403693a9015a16240d5828105b20452005c00b0576072c069850f022902360c380a9015a003c036815b0e7e0f2c977937905960742036c0ad00da040c08080a9001e3e647fb86c509c20d343d5406d8202040c2398187282e024c023810509c258ac81e903522f21d740888bb10d4e01b48778575011904462398093239a3fcc17980652c250416054800e8207061c0548103008e4524049800f09c240f420291790eba54d2081c0a90792066c0944101830e435405480ad001d02a605480ad0026158c339854a815302a40328069030e40c482292508153061c049949b015213841b8903c815302b40c380a90aba083c08080130a9a040c02c8105022240c43af844d0a6e3fd432b811b07fa0ffc02390e8823711342fc834508750446056801322de044408d8287015a004c2a5916f065a04741ca81cb024a043408f41258ce6141a08fc551159e1c5c2b1411d815a073c0e6854b021a29ac3c68a6c8237046c0e6831d072e0f4208dc2bb07261622088c6bb0e9104160568013010a04140888173268a046c0e7936b0229046e056810102060444082820f00261d2436386910d1205cc9a28059015a021408d92fb0509046e08d800a822304140568187002640c427493450222116a08dc1cb0229044604283cb039e1072082c1050ebe1e8a082c0ad0a9602b4081832d025e07345a5410389da526c049837124890406056819881ff06841a083bd07aa29ea07ec3a706da013a07bca8301ee1e4c54440f78f1a2a2c9e7879914f503b60a68daa81d301c4087824681cf14ec95640e58bb6197200ec407000a007425640e1811e54fc7b040b78282346a048d1c31a4d01d60b5810280bf170c699404ba6be11cc258930b0bb1006600c842106b5006600c861d259e114c0708d1d00961394271802922a602dc8f2813f1896315c8e18c5a8053114c30e809302c63d840148638809700640708d1d1a3634ac6938d2d028a470a00cc45309aa038468e8019009601a4051923f0eaa349c696854700bd00660498019004e16b42cf80e705e257fc6178c5d04b24c8403a4019837a187422980e50c3a)))) (q (q (ReplayFast.packedGroup 6 0x57dc0238029001a005475f87a306321d6c0f08205275a0872035cb470ae658fc008800901aa44ec38e405f802208e432a83710ca6092497c95f7041a518c23a872c805300540708009002a1874229857d01a1008e2a3853b1b410036004801508da108484190e5001a023c39a879b159259b4070857320050036090801508da108484190e522ea000c08c810d00461aec5648029050a4be435d8ac9001a1e6c3d0810721ca0fe4143838f0e7e0de410e84970ae62d8c08181172ba601ac56d8e868053006c5ce80a8804745d484190e500523e3402f801b0045017e0088015210600a4a1e831d0f4e1d6c17286bf1f1a11b41fc917500061084086811921ca1b5c142821d0e664c5ca1b85730d4e040c23a8e2506e2044c7be4029a2ea420c97c8285004709640574015a10645d400180151efe087c7c0962d01f500560728023026e005409891750006046407481328047002400883e9024201a4210935f00be0d6c9804015823a0394841812122ea004400483e918721b642c2881700b601dc05382ef05ce208400a8023080a048c10e821b07160a1c01491228247002400a840502460a14229861d0052065a091c0110d8a3d8424d826b2c2e3f4a08ec0e5210604841ea8767070204741c2831f187e046c09b83c717a2006c5ce411b801210849af913726410396b2b8011026a4a04841812122ea04dc0978123187e0f1c072807702362e741428bd08237004461f80e507ae0b943b388c3008e4be4b1f801b03c215cc9cb8319168e2e5408d40e587520eb407289bc827708b41e34137824245d41fe878902322af209ad08322ea000c08c80e9026204cc859964e82670484711908322ea000c210807b0f7220f409980190b7a2fec702413393023bfa098d08322ea000c096c2451c5104ae2a3847a815f2e7408c8003015e02a207dc285173a043405440e181c2002200cc0fb0031048e17682fd0f6e048a092c2e504b650e2091c6db0db22d1c1848d168243002c8ba908302424be408c80410022026400590af239611240ae873f278a0e3c5ce811482430044004846d08420fe4020817109c20bccab083eb014214ca080c00900221d7c08080a3014a14d429b844d239a407208ecf610c3a0e1431c40e380221384071411b854e577c5ab40e58c46039208bc2eb2389042600887730e120772082c69d0d1e1d2c80c926e8207040c54385ed15a1040e2f085e7150903f66d08da3075e367207dc5e10bd62b52073cff70f5502ae2d6859f04b1027e25c8a80812f2a242628a82809b09146d240418012002c04b95d902be02ac08c8003021a010424a956314d1010600480110016025c0558003021a027c073811902be576407d80411b9636240268ddd1c2a000c1228a5d0cde09641978e168083002400580ab012e57642a9804081cf00240558003021a04640af95d91af63684b0187d50f7e42e407d8da4813f002404f800b0156046404b815f2bb2039c07dc42d14cd03be2d28da881cf002400580ab0232000c53585531af603bc6d2409f8012002c05581190006025c0af95d91b4238646e5810f051e29848418e1508de091452e409780120044005818f267213b404c80ab000e037400181190c22127c04382a52a3e04f409f816506e610dc198837b06da0ddc04b809f1c3200dc07d80e71bf6102c40c40fb81323864216860c813f004400480ab0006002c99c809901ba046427680070c22021c152951f027e05940c7813d06e610dc198837b06da0ddc04b810f0aa6122400880092672026406e82a52a3e002c0b2818f09da04f41bb836d06f610dc0558119000e03ec04f856d02420adc558409f80124ce404c80dd054a547c0058165031e13b409e837706f602ac08c8007013e2b1207dca952616048404fc641013d025e6d48da10912365c1478097017a09bc1558d94812f043401b8a9f15222a3c54a8097151a4c2c7fa81210f7641c454e8a9b21721c9c53b40e781320364073800909da4ce40c7813d0372021a073c009031e104406c88b30b9a508a06ed523001103660048069020a1042043c00901ba558c04c84950156002c08c800309da063c81c93392a46127c0738da11c32043c5398ac501b2069c2af86650cce29a470d8e171c2a05941c1836d010e07e2073c00329ce49044188837107620f43ea87c3023636a4808810d23f642e46ce84271729037600484950156002c6f681190236366a06cca73158a06b455840b7821e000a054d40514ed02660088009013213b41b893e4813300240c780a70042547c04c800b02ca00240549522815f043400140a98012063c05380651166410c3478ff3267213b481c93f1066246fc010951f06f60dcc1bb80af01fa04fc0118015013202ac04a844b001611b4054842d271e2e741a580b71b4e0464001810d25a902de08c8003021e02da054c11900061bb41928239015202f406c810d00f61efc3f782951c2d036613986731ba902f6b448da6816f2a6453781ad15210266008800909da4ce40c7903d07ce548c82d83710c464fc404c808c815f00249f280090022002c276818f06e24102054c119022901b603a80090152067c049800b07da12648e590af00da0572054c0110d3a02f2036c00900220fb4048819f00160fa439f838d071e0e1c3138e7700da15b42b8857513e602ac03484110066) (q (ReplayFast.packedGroup 6 0x54a02825900be06840038029006a03ec2108103094e047ca9e934c806b420c0378003002a501412c805f00ee001c1fb8029210601bc0018015280a096400c86dd006a48ac0928511008100d61799560805300bc841806f00060054a02825900be06840038035007e0fec087807b0f7220f408c80f70cde00a201fc06f2106000c00a940504b201dc02f4035a10601bc0018015280a096402f81a1000e108408d80d90ad616cc88091cb2bb2057c162402fa10601bc0018015280a09640178dff084201e2017d083002a36ecae6908300be01bc00180151b7600e440c87bb0fea501400385792492373a014c06f0006420c7008e2d00a63d4c4c08e2b0202387a00ac02f00de000c00a8029048a001c2d6866f03d2363a017c02f00be01bc022402980be01bc0d08119005200be0038035005e07f47c980150b5a011c333866f08da38ac21083f7013204d43ac402f802a01bc001805f021e091400385af210629dc53e83f714fe0adc017934314f500d602f806f00060054122810f000e16b40239083216e080433c8a7d08420fdc00c86670cde04d471580951c5900a601480070b5a374433780148053005400385ad005219bc6c74029802a001c2d680290cde385a014c03f00be01bc001810f002a42e43dd87db048a001c2d69083034201fc0418029148a00d2041c273027219e439f8e2c806b011c9a580ad00be01bc00a80070b5a166c84181a10cf2020c0a490af0c4e04047bc80351bcd020e6ef873f1c4501fe00a866f00fd00a61fb8119005101fe02f806f0006043c00a90b90f761f4400385ad0b3616bc6518ca5219200dc8068a2e807f017c0378003021e005485c87bf0fde1eec3fe80070b5a19bc14d810b0e2a11b41fb8e172396387a00ad083007e00546ff403f807e420c70a806f000601041d78e1c807f001c2cd805f00de000c8418015007e32746508dff1bc200dcaad88191c3a1efc06f87ef24ba472c857873f027e1d4c714403f80be0ef400a805f00de000c841810f000e16b42cd85af008e32746508dff006e0534864955b103238743df87ef01be06dc04190ef24ba059c71483750a66040401f4015a106005403f405ba49e1ceca7c40118022161202cc01100b500fe008803e801301640044095812a00220a4c19f001101fe03f8008828f00441f240df8022037a062c011018905160088162828300442d3413baa4a002205cc0b9001104de0088176826b00440f541338f820022098c6b5001104ae9f28008825300448ad4125802213da091c0110925048699c8008823f00448de40f3802203ca08ec4530011046e208800882234584004410780221122081d321001103f6094800881f74fac00440e5a9160022070c237001103569fb800881a34bcc00440afa6ee0022056c01107d102ae008915c8153450c00440a7814e0022051c0a30011019e033800880cb019400440a580220eaa050c0110745017602e800880670044019409f831e002204bc0a10011023e0c2800881130294004406980d2002203cc05f00de01de001810f0342046453e405f801202b4037800708da10b421083f71b4a0fbc00880091b3a000c0268da518e631d42d680ab1b2a00649bd8da929261bfc229401997421af42dd800d801a006403b8b9880532a4c85b8a7c802b002402393eb08424c845d88088800f002484180ad000e45d408c801509024be49af8259005200bc02f8107001a006403bc4bd173d017e0048041239642bc03c969f0e7e25ea017cbaf012d00a600a848125f2420c8ba8248802b002405691750232420c001801525f20964a02810d14fd00560048077005200bc2709037015a45d408c9083000e000c047805f04b2027c17982e52ac250f400a409f80221d5c5ce82850385017e00480110922123c06f84e1206e420c8ba804700be044492e80dd21aa02840c880cb286d023e00480110922123c06f84e1206e067c11c8249008e57dc10281110eae49741438e7703c25124a324077801200a401784e1206e067c8ba9083000e000c210841126be01fc34c925f04b22e74142940516d900be0049083000e01dc017935f02364d4c90288b280ef002405691752106001c001810d00ee0f4c6d1407780d637fc0958e1c80d7422c3dc883d023e26049ee8e208053002405691752106001c00180410052043407e80a92172012c3df885d0cce4ae2025c5470aa6384a014d083000e1084025802e801b00345414019898e13045cb400d813e29fa003c009015a04848ba800308da10840068029000e006408c810d012e29fa00cc0030f12046400ac10d15022a2425f8a82800f0044006801508da1084841812122ea000c12c8a0905fa407c02392f90902001c0ea805f0632043400c80a880bf0bc40924007801211b47f2813b0c461eac0038509261500a62368421210645d4001802900a609146ff4029847200a4006801508da1084841812122ea000c124804725f257dc240807704fa017c0478ebf049e01ac054ce151b4a38746ff8553021e11ea047c01107d208341c293a480bf00440048239049257dc97c87ab29521ea41f4820d00be1d849a2847502320eac16a864f237e2d1c0b38e151b4a38748938dfe80ef0044afb92f9001a005481a848f00ee1eaca5485090d5d01de0238029002a01dc39f8fcd217901de00892f9091e) (ReplayFast.packedGroup 6 0x4f4c1ae404385da258c08b4021802e1624010835d27a60ba4189943f2a6222045a380b90949009639d8f61026e18ec3a08003004a005c2c482e100860d74010cf9722b2039401081108087005c2c4859502ae143ca39801d01f201dca028082804b1cec7b081370006009461c801d00865014017850f07e6020a017c73b1bce00bca8d835c805f1cec6f3915901da1bea012c13700ee007661c80270039000e001846d004a0142001c00300a2000c012c73b0f4649ec12780130212004c005906900fe00940ae805d0275000e006801700ea000c39d824f24f61e8c1e78109287e4cfc834802f02760572001c01707aa109c0008007000604bc6fb80311b5600ec2da400380060034038801707aa01d4213872f009a1db40368c3905da01a4094404d800600340388075084e005c17b82f9025218c431a8609009a00c4ad0404d87aa30e46f383f3009a388c25a8dab077a2f2c5e3851d178901d608e92d1026501c634a86a10c3e1644019918e80db005c1ea872f0eda30e42138001001a000c03680698c6218d430483f300d101b60a48129014a0bfc34b85092b364bfa034cde7002e0f540268e231b560ef483d404d81c60df481e847301e20452001c6db0bfa17d40268003001a005c0008427015604cc79885dd0c420bec17482f52b360f3c93d876d187201866f3801701d236ac08980ff055e2a82001c04d0bea004c028873b0d060184001808f066d018639d80130bba1e8c17a801300621dca028c01300c101362fa85fd0d421a6c30f85c70b8a052431c91530ed601342a585c50c3e05242fa91530d361dac2fe86a10b8e18e40ba804d8292005c052838907aa12bc2868c391c46379c6d5814300932b6c04486fa8067518c140402385d652f425a401fa322119c0ae400f816600ec0078d97297a36943378da7003e047430e8c751b460034011803322a6089c05540338cde369c08e84e309ca31d49b88c491b29008e08e84d50c3a00346d080230162598c62487151b2a4a049458ccd0b5609fc034830c803f36a4a5e8338801f002c0248da5066600c402880490016369402680331af631d401d800d04fe007c6d49471001e3684035810d027e020200fc01f02390146024800b068d01260058049297a3672024c00b006635ec28d803b00a60124018806d1b2a01447ac80750f760acc6d4406d86a2033c1b08dab1b421c542a884dd2cc50126019804928d61eec62f40498016146c0368da0806701c4018400d802e31cc0068121000e320c71e8c6e801b005c6398085004e30bc172801705e6566c236869101264a8c352800701221bcc2ff849929ca0b0c019801b050e0034121873f0a320e0c1a081e50bf2043c15c8ab5181a3df415e8aa48067012c17282f32b360b1c164804918e60a14019810f01463322049c017004e0b94179959b0d4a4bfc34886a5000e1262048c2e50d3e1a44177876f0de20f5c61c8caa810b02140138017000e335417282f32b360244639810f158902466498cfd0aa6002c6394085800e122c2448ce48103030424581fe809702140138085000e315491d883b0f86005c05e82b52111011e0d0804b007e009c087803f004e001c24a956300e62b1201fc07f012500c60058095006213b404f80990016023c0408047007e04f481e807300420314068876d01ba04ec02d80910a1e034c04b409180b6052400380292395016e003800b00b61cec01280e68103023c0208031013e22bc81e4031801600c4047809280630104040808f0062002c039815d021a41a402f80ad0122435419d8aa91559023e005807e8063002c040807f013600c4005808f016e0246270853101765a42047c0310122001c040809d011e02ee0a484e10a621c2408e873b1ced027600580b6811f023c27a851b02720a1c036810f0139026e018800b013602de0ae9068813700c404d850f00bd02be54c8a910366297a04dc00b02a5025e09c841c805b00b4077810f0abe17dc1f98a9081230244040408396e613145b7408180160252018c00b061a05840408447012e021c041810f14d6154c01840838016020a04bc00b0082024a040c00b010202560138093800a156a040c00b02c20c3404880811bba024c6d040818016020403f4093821a4c22048c00b00e50206003800b061a023c0408082811f375c6c1832b1b8900c66c480311bb9021e18d959a8107366484d8d7a8103030c91984dd1b01011e04f804680af015c7ac4071800e0264043815900d50126038804880ff01c405d407980e2096a03bc07104b1000e215800280df0d9c001405d80ba000a02dc01700b501b603680fc80d7001c048406981f60202032c0070475017e0038444808f002caa04045811e0f12000c06f000100fe04f929e806b01a420f402f80d201947f9809721a900a604992610931009e03780028033109c0574015801613e2003c06f0006009c00c9083002a501401a807b0f7220f43dd87f50052001c2bc89811c3e36e401c8224804f006403790832cae000c00a9405006a01ec3dd87f5000e15e46d98e01007254546e34019803201bcb2b800300be00a4035802e803301bcb2b8003002a017c0148019192e31dc91b8c868033001c014965700de420c0018015280a18742cb8145023a1bfc96885a904b2009c864809b003100d602f806f016d00a6841806f0006))) (q (ReplayFast.packedGroup 6 0x52f44c08de88023001c6f9400d802200340048fa9000a000c039800f021e139c000804b000e0f8c2898745093203245b1810506de02ba008c00d09ce0024003858a801b00040258009000e00140018073001a0a1c0088013002a04342eb8547153100560068009000e00040a484e1028242bc02f91190051004e0018005001e0022008c073136a043452f400d800a000c0398009000e0034555810d001e360c0318def00d6017c16b855914d50036002800300120434007800d0022175c001803b0002018c2458d8f1b0a0fc433786650c02363400c84b2802300240018005001e00340a4806b00be4cb432780351c7a3612006d4770005002601f8005800200240028007001600040454009802e03f2002c0170791000e03780948003000c00b800d000e00040028fa9004e11b4007810f0012033c03a84270022004c6d98d7d00fa451a009c0010006001c0028027002e003c2368009019e003403a84270022043c7d4823d00f61eec3e887ff00ca04fc009939523be35fa009c9771b2100466f48dc51b6237d40298039272a1e4485340098006009c0048013006e0042009c001000600147d480071b06005c013800f267e018c6f740118002000c00b8005004e003c00380091be2422c3dd87d11f5203346c140098006001400b8001004e003c3a38ebf001a00ec0048269018e01542bc851121161204ad8400980060014013803b002e003c0878077280a01ec3dd87ff10660194008850b023a002431e8dbe801312041fa80090b02373a008c003002e009c007810f00e6122c53f40098902142c1fa811d0b02049a002c001000a000c00b80071b5637dc2369393004e364c0878009025a01f403d40098006001c00280011bee375400680cf00ea109c6e08e2f00ae3812002c003002e00043a38775000a003c087855f002645bc004846d03e2036c1ca933515661e3c567400980261dd400880090de9004e001801700020014007855f021e1dd43a380130ece021c56787871599004e0008747025d00462368002801300043a385ff063a26449f04005804e000e028801300021d1c001803f001605f40ad92ef27662f24280939b09ca1e9c0228772800700041e5855b00020f2c0014001802a0684000800380fe0012000c015034200240038001020e051c23690690042000c0ae80d501ba04ec095805b2acd000600480010036007400889fb0dde1af49f04011804e00540d0801b07aa0004004812f025a11b40008007004e3e7c06a801b001200540d083d5025e32b47118de7003a17dc0068023014e0044012923f006a007c01381a1014a145430f8f2f266a03a407f402380b2008a012d35307421442011c089009a008a00ec2ed00020034004846d004e007400fc01f27d9007617482eb000e047405285112a6244dc00e402397062e1c2908b5a80370034004801b0f46093c084928b02620a0200dc0090002001c00d8022803b00d47cf401b9d7e003409880c7014a0074310801a8047204414086bd2a05007675f80c7287a1442000c00d002a068400480030dae000423686eb0dce17fc2fc86050c72204434193e106ca11348c884770a2a45a40ae931701c2529c8e980a68003000c0068075000200540d0800907aa4a948b7801d1022167437882e70502013c15d80231bcd0076001800d00ea4a9400e801503420004004934f004a081c0fd802b002a06842fb83d5155d00ae079933a804b00242d0800322de01d400a860b0bee06841ea80730046379c0748a7b156e0abc07a8aa100562a9a011c1a100e617dc1ea810f156e1ddc55c401d800600540d083d5001a01d400080090bfe18149f09007132250fc030855f03e1005600a801d002e00c46d14021800e472c8348ff701ba057200ac01d002a00fa00ec01d002e003c013401f818e0a0200ec009002616242b4855b252215541a9854e80370b9c18e914a801f001c0078d9a801300240ba873b0a9500263a0873b000e005c23683d50012006c0018c3901aa048c0538eb3020e02fa00dc0270e76005c1ea846d001a1b5c7e38f51278a12742fc813300e204a4a1f863500590026236800d0e821cec00d844d001218dc00e86d72b4e17e401990c8803b002431b873b00361384711850d0a12139c271844d004e005c1ea846d001a001c3a0800301aa3e7c07d90c90066174c20785cf016a007403b807901420bac065401d80924f9c1228ba08013006c28684e709c61384226873b1bce009c00b83d508da0034003872f0c76007c001801d01aa3e7c053800901f6045c1ae937105b5007e2ff95a680371cec00b83d5001a1d0405281250c6a0084287803100361b5c7a893c50046007a010c0a50c6a187c092811d0e76005c1ea800d0042006c04680e28043029431a81250e76005c1ea846d01ae1274017401d8e821cec091801b0c6230e439d87410246007439d83f2803b1cec71180a50112138c2848b611e56045200dc7410e76000c7b08137004a00842878c39003a0fcc021943f009a006c80b811480871cec0128f61026e008461c83f30a1e00740018043015201cc08a402180060094021873b1ec21d04397806700ba00848d280a680bb50fc02e4067826e007202ed293009b08a403c404380ce017494d8881062601e2010c0030e763d8431d8137004a00843a080a70086013461c8de6809b) (q (ReplayFast.packedGroup 2 0x32000c013000600340048007021e00040ac8d83006e018c6f784e1000a37dc39f91cb090228bc3ea87bf103242e46f494bd1be100160018037000a00340398013021e04fc2af83c10ea62acc3f5803d0fa2120451740018026000c006813f0012001c00080110062375c6f783bd20a219bc3f48df1107a) (ReplayFast.packedGroup 1 0x600040038008800300140004009801e0002003c01700030004005803e80030004075808a800b000402080468003004c00180010992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36163 : (runProg 6 (evenMask 217) (s36163,get4 s36163 0) p36163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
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
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h102 h103 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z916,(R Z4578 u36 36),Z916,Z916⟩,⟨(R Z1761 u102 102),Z5661,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2688,(R (R Z7006 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z180 72),Z3763,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4944,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2117,(R (R Z6061 u6 6) u70 70),Z2117,Z2117⟩,⟨(R u57 Z2915 57),Z7466,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,Z4142,Z560,Z560⟩,⟨(R u91 Z1393 91),Z5091,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),Z6598,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),Z7794,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z755,Z4346,Z755,Z755⟩,⟨Z1539,Z5364,Z1539,Z1539⟩,⟨Z2557,(R (R Z6921 u6 6) u70 70),Z2557,Z2557⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z4624 u112 112),Z935,Z935⟩,⟨Z1845,(R Z5758 u36 36),Z1845,Z1845⟩,⟨(R u101 Z2734 101),(R (R Z7029 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z331 72),Z3835,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4968,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R (R Z6088 u6 6) u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),Z7526,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4182,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5120 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R (R (R Z6718 u6 6) u70 70) u85 85),Z2392,Z2392⟩,⟨Z3179,Z7839,Z3179,Z3179⟩⟩,⟨⟨Z777,Z4404,Z777,Z777⟩,⟨(R u27 Z1565 27),Z5394,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,(R (R Z6940 u6 6) u70 70),Z2580,Z2580⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4682,Z1005,Z1005⟩,⟨(R u37 Z1879 37),(R (R Z5953 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7135,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3883,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5018 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2230 44),Z6364,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),Z7735,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4256,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1500,(R Z5156 u36 36),Z1500,Z1500⟩,⟨Z2439,Z6798,Z2439,Z2439⟩,Z3201⟩,⟨⟨(R u72 Z805 72),Z4468,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u24 Z1626 24),Z5452,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2615,(R (R Z6958 u6 6) u70 70),Z2615,Z2615⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,Z4907,Z1053,Z1053⟩,⟨(R u37 Z1971 37),Z6018,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2860 56),Z7383,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u10 Z482 10),Z4088,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1358 u74 74),Z5072,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),Z6536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3066 44),Z7763,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z721 u70 70),Z4302,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1517,Z5214,Z1517,Z1517⟩,⟨Z2459,(R (R Z6886 u6 6) u70 70),Z2459,Z2459⟩,Z3246⟩,⟨⟨(R u65 Z866 65),(R Z4528 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5533,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 Z2648 56),(R (R Z6988 u6 6) u70 70),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z4592,Z922,Z922⟩,⟨(R Z1786 u36 36),(R (R Z5710 u36 36) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),(R (R Z7011 u6 6) u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z187,Z3778,Z187,Z187⟩,⟨(R (R Z1147 u70 70) u88 88),Z4949,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6068 u6 6) u70 70),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2930 121),Z7480,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4150 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1400 27),(R Z5095 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z6618,Z2361,Z2361⟩,⟨(R u121 Z3142 121),Z7808,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,Z4364,Z760,Z760⟩,⟨Z1543,(R Z5373 u36 36),Z1543,Z1543⟩,⟨Z2563,(R (R Z6926 u6 6) u70 70),Z2563,Z2563⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,(R (R Z5771 u36 36) u112 112),Z1851,Z1851⟩,⟨Z2753,(R (R Z7033 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z384 72),Z3858,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u24 Z1203 24),Z4994,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R (R Z6096 u6 6) u70 70),Z2209,Z2209⟩,⟨Z2946,Z7555,Z2946,Z2946⟩⟩,⟨⟨Z640,Z4200,Z640,Z640⟩,⟨Z1449,(R Z5128 u36 36),Z1449,Z1449⟩,⟨Z2420,(R (R Z6723 u6 6) u70 70),Z2420,Z2420⟩,Z3186⟩,⟨⟨Z783,Z4422,Z783,Z783⟩,⟨(R u91 Z1584 91),(R Z5401 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R (R Z6944 u6 6) u70 70),Z2584,Z2584⟩,(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3663,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1019,Z4690,Z1019,Z1019⟩,⟨(R u101 Z1898 101),Z5958,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2813 56),Z7164,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5029 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z6390,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),Z7740,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4268,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1504,(R Z5175 u112 112),Z1504,Z1504⟩,⟨Z2443,Z6835,Z2443,Z2443⟩,Z3205⟩,⟨⟨(R u72 Z811 72),Z4478,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1645,Z5462,Z1645,Z1645⟩,⟨Z2626,(R (R (R Z6963 u6 6) u70 70) u85 85),Z2626,Z2626⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,Z4912,Z1067,Z1067⟩,⟨Z2011,(R (R Z6030 u6 6) u70 70),Z2011,Z2011⟩,⟨(R u56 Z2867 56),Z7403,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z5076,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z6552,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3093,Z7767,Z3093,Z3093⟩⟩,⟨⟨Z726,Z4314,Z726,Z726⟩,⟨Z1524,Z5314,Z1524,Z1524⟩,⟨Z2511,(R (R Z6891 u6 6) u70 70),Z2511,Z2511⟩,Z3257⟩,⟨⟨Z894,Z4542,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5552 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,(R (R Z6992 u6 6) u70 70),Z2656,Z2656⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z927,Z4600,Z927,Z927⟩,⟨Z1800,Z5727,Z1800,Z1800⟩,⟨Z2700,(R (R Z7015 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3787,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1154 24),Z4955,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2160,(R (R Z6072 u6 6) u70 70),Z2160,Z2160⟩,⟨(R u121 Z2934 121),(R Z7490 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z584 44),Z4158,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1421 91),Z5104,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6676,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨(R u121 Z3150 121),Z7812,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z768,(R Z4382 u36 36),Z768,Z768⟩,⟨Z1547,(R Z5377 u36 36),Z1547,Z1547⟩,⟨Z2568,(R (R Z6930 u6 6) u70 70),Z2568,Z2568⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),(R Z4652 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1860,Z5793,Z1860,Z1860⟩,⟨Z2784,Z7058,Z2784,Z2784⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z3868,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5003,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2219 u108 108),Z6154,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7594 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨Z1476,Z5139,Z1476,Z1476⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6728 u6 6) u70 70),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3193⟩,⟨⟨Z790,Z4436,Z790,Z790⟩,⟨(R u91 Z1591 91),(R Z5421 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2588,(R (R Z6949 u6 6) u70 70),Z2588,Z2588⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z4708,Z1031,Z1031⟩,⟨(R u101 Z1903 101),Z5986,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2845,Z7306,Z2845,Z2845⟩⟩,⟨⟨(R u10 Z465 10),Z4064,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u10 Z1324 10),Z5042,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6412 u85 85),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7754,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,Z4278,Z687,Z687⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨(R u44 Z2447 44),Z6857,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3209⟩,⟨⟨(R Z826 u112 112),Z4492,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R Z1654 u88 88),Z5473,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2633,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2633,Z2633⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R u24 Z1097 24),Z4926,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2086,(R (R Z6040 u6 6) u70 70),Z2086,Z2086⟩,⟨(R u56 Z2873 56),Z7445,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R Z5081 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6560,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),Z7773,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z738,Z4322,Z738,Z738⟩,⟨Z1531,(R Z5320 u112 112),Z1531,Z1531⟩,⟨(R u121 Z2525 121),(R (R Z6896 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3262⟩,⟨⟨Z904,Z4552,Z904,Z904⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5591 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),(R (R Z6997 u6 6) u70 70),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4614,Z931,Z931⟩,⟨(R Z1813 u103 103),(R Z5737 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2719 37),(R (R Z7025 u6 6) u70 70),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3820,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,(R Z4959 u112 112),Z1193,Z1193⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6084 u6 6) u70 70),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2938 121),Z7513,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4168,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),Z5115,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6713 u6 6) u70 70),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3173,Z7817,Z3173,Z3173⟩⟩,⟨⟨Z773,Z4392,Z773,Z773⟩,⟨Z1552,(R Z5383 u112 112),Z1552,Z1552⟩,⟨Z2574,(R (R Z6935 u6 6) u70 70),Z2574,Z2574⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z4666 u112 112),Z989,Z989⟩,⟨(R Z1868 u108 108),(R Z5851 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7097 u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3879,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5011,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2224 44),Z6310,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),(R Z7629 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z668,Z4248,Z668,Z668⟩,⟨(R Z1495 u85 85),(R (R Z5150 u36 36) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2434 u103 103),Z6774,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3197⟩,⟨⟨(R Z799 u8 8),Z4448,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),(R Z5436 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,(R (R Z6954 u6 6) u70 70),Z2592,Z2592⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),Z4732,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1961 37),Z6006,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7359,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z475 10),Z4078,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1354 u74 74),Z5064,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2281 37),Z6496,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7759,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,(R Z4288 u112 112),Z707,Z707⟩,⟨Z1512,Z5196,Z1512,Z1512⟩,⟨Z2451,Z6870,Z2451,Z2451⟩,Z3234⟩,⟨⟨(R u1 Z840 1),(R Z4516 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1658 u88 88),Z5487,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2642,(R (R Z6983 u6 6) u70 70),Z2642,Z2642⟩,Z3441⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1106 24),Z4938,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2102 121),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7453,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4130,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6570,Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z7784,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z751,(R Z4330 u36 36),Z751,Z751⟩,⟨Z1535,(R Z5353 u36 36),Z1535,Z1535⟩,⟨Z2541,(R (R Z6900 u6 6) u70 70),Z2541,Z2541⟩,Z3268⟩,⟨⟨Z909,(R (R Z4564 u36 36) u112 112),Z909,Z909⟩,⟨Z1753,Z5606,Z1753,Z1753⟩,⟨Z2681,(R (R Z7001 u6 6) u70 70),Z2681,Z2681⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z918,(R Z4580 u36 36),Z918,Z918⟩,⟨Z1762,(R Z5673 u112 112),Z1762,Z1762⟩,⟨Z2689,(R (R Z7007 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨(R u72 Z184 72),Z3773,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4945 u112 112),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2118 44),(R (R Z6062 u6 6) u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2916 57),Z7467,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z5092 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6606,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),Z7803,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,Z4348,Z757,Z757⟩,⟨Z1540,(R Z5366 u112 112),Z1540,Z1540⟩,⟨Z2560,(R (R Z6922 u6 6) u70 70),Z2560,Z2560⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4626,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1847,(R (R Z5761 u36 36) u112 112),Z1847,Z1847⟩,⟨(R u101 Z2738 101),(R (R Z7030 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z332 72),Z3837,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4969 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2179 44),(R (R Z6090 u6 6) u70 70),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2943 121),Z7528,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u91 Z1430 91),Z5124,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R (R Z6720 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3180,Z7849,Z3180,Z3180⟩⟩,⟨⟨Z778,Z4412,Z778,Z778⟩,⟨(R u27 Z1571 27),(R Z5397 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2581,(R (R Z6941 u6 6) u70 70),Z2581,Z2581⟩,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1006 24),Z4684,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1880 37),(R (R Z5954 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7142,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),Z3886,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5021,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),Z6370,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z7737,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z674,Z4258,Z674,Z674⟩,⟨Z1501,(R Z5158 u112 112),Z1501,Z1501⟩,⟨(R u44 Z2440 44),Z6800,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3202⟩,⟨⟨Z806,Z4470,Z806,Z806⟩,⟨Z1629,(R Z5454 u36 36),Z1629,Z1629⟩,⟨Z2616,(R (R (R Z6960 u6 6) u70 70) u85 85),Z2616,Z2616⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,Z4909,Z1063,Z1063⟩,⟨(R u37 Z1972 37),Z6022,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2862 56),Z7388,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u10 Z483 10),Z4092,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u27 Z1377 27),Z5073,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6538,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3069 44),Z7764,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4304,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1518,(R Z5215 u112 112),Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R (R Z6887 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3247⟩,⟨⟨(R Z878 u85 85),Z4530,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5535 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2651,(R (R Z6989 u6 6) u70 70),Z2651,Z2651⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,(R Z4594 u112 112),Z924,Z924⟩,⟨(R Z1787 u36 36),(R Z5718 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u120 120),(R (R Z7012 u6 6) u70 70),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z191,Z3780,Z191,Z191⟩,⟨Z1148,Z4950,Z1148,Z1148⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z6069 u6 6) u70 70),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u121 Z2931 121),Z7481,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4152 u36 36),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1401 27),Z5097,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,Z6662,Z2362,Z2362⟩,⟨(R u121 Z3143 121),Z7809,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z761,Z4368,Z761,Z761⟩,⟨Z1544,(R Z5374 u36 36),Z1544,Z1544⟩,⟨Z2564,(R (R Z6927 u6 6) u70 70),Z2564,Z2564⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1854,(R Z5776 u36 36),Z1854,Z1854⟩,⟨(R u56 Z2764 56),(R (R Z7034 u6 6) u70 70),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3859,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4995 u112 112),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2211,(R (R Z6098 u6 6) u70 70),Z2211,Z2211⟩,⟨(R u57 Z2947 57),Z7559,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z642,Z4210,Z642,Z642⟩,⟨Z1455,(R Z5131 u112 112),Z1455,Z1455⟩,⟨Z2421,(R (R Z6725 u6 6) u70 70),Z2421,Z2421⟩,Z3187⟩,⟨⟨Z784,Z4424,Z784,Z784⟩,⟨(R u91 Z1585 91),Z5403,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R (R Z6945 u6 6) u70 70),Z2585,Z2585⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨(R u101 Z1899 101),Z5966,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2815 56),Z7167,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z455 u74 74),Z4054,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z6394,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),Z7742,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,Z4270,Z681,Z681⟩,⟨Z1505,(R Z5176 u112 112),Z1505,Z1505⟩,⟨Z2444,Z6844,Z2444,Z2444⟩,Z3206⟩,⟨⟨(R u72 Z814 72),(R Z4486 u112 112),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1648,Z5463,Z1648,Z1648⟩,⟨Z2627,(R (R (R Z6965 u6 6) u70 70) u85 85),Z2627,Z2627⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1068,(R Z4914 u112 112),Z1068,Z1068⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6031 u6 6) u70 70),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R Z7422 u85 85),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R u27 Z524 27),Z4100,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z5077,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z6554,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3096,Z7770,Z3096,Z3096⟩⟩,⟨⟨Z728,Z4316,Z728,Z728⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨(R u121 Z2516 121),(R (R Z6892 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3258⟩,⟨⟨Z896,Z4544,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5557,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2658 56),(R (R Z6993 u6 6) u70 70),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z4604,Z928,Z928⟩,⟨Z1801,(R Z5733 u112 112),Z1801,Z1801⟩,⟨(R u37 Z2703 37),(R (R Z7022 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3789,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1156 24),(R Z4956 u36 36),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2164 u108 108),(R (R Z6078 u6 6) u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2935 121),(R Z7491 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z596,(R Z4162 u112 112),Z596,Z596⟩,⟨(R u91 Z1422 91),Z5106,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6696,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3155,Z7813,Z3155,Z3155⟩⟩,⟨⟨Z770,(R Z4384 u36 36),Z770,Z770⟩,⟨Z1548,(R Z5379 u36 36),Z1548,Z1548⟩,⟨Z2570,(R (R Z6931 u6 6) u70 70),Z2570,Z2570⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),(R Z4656 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,(R Z5799 u112 112),Z1863,Z1863⟩,⟨Z2786,Z7065,Z2786,Z2786⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z3874,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u24 Z1212 24),(R Z5005 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2220 u108 108),Z6158,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),(R Z7595 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z651,(R Z4226 u112 112),Z651,Z651⟩,⟨Z1483,(R Z5141 u112 112),Z1483,Z1483⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6729 u6 6) u70 70),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3194⟩,⟨⟨Z793,Z4440,Z793,Z793⟩,⟨(R u91 Z1592 91),(R Z5424 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2589,(R (R Z6950 u6 6) u70 70),Z2589,Z2589⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,Z4722,Z1035,Z1035⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5990,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2847,Z7343,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z469 10),Z4066,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1329,Z5044,Z1329,Z1329⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6418 u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7755,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4280,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨(R u44 Z2448 44),Z6859,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3210⟩,⟨⟨Z830,Z4496,Z830,Z830⟩,⟨Z1655,(R Z5474 u112 112),Z1655,Z1655⟩,⟨Z2636,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2636,Z2636⟩,Z3415⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1099 24),Z4928,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2093 121),(R (R Z6042 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7448,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6562,Z2325,Z2325⟩,⟨(R Z3102 u108 108),Z7774,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z739,Z4324,Z739,Z739⟩,⟨Z1532,Z5324,Z1532,Z1532⟩,⟨(R u121 Z2529 121),(R (R Z6897 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3263⟩,⟨⟨Z905,(R Z4554 u36 36),Z905,Z905⟩,⟨(R (R Z1735 u36 36) u38 38),Z5596,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2675,(R (R Z6998 u6 6) u70 70),Z2675,Z2675⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4616,Z932,Z932⟩,⟨(R Z1814 u103 103),Z5750,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 Z2720 37),(R (R Z7026 u6 6) u70 70),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3823,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,Z4960,Z1194,Z1194⟩,⟨(R Z2168 u74 74),(R (R Z6085 u6 6) u70 70),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),Z7516,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4172,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),Z5116,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R (R Z6715 u6 6) u70 70),Z2382,Z2382⟩,⟨Z3174,Z7834,Z3174,Z3174⟩⟩,⟨⟨Z774,(R Z4394 u112 112),Z774,Z774⟩,⟨(R u27 Z1554 27),Z5387,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,(R (R Z6936 u6 6) u70 70),Z2577,Z2577⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z990 24),(R Z4668 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1869 u108 108),(R Z5852 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7099 u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z3880,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5012 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2226 44),(R Z6350 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z7691,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z669,Z4252,Z669,Z669⟩,⟨Z1496,(R Z5151 u36 36),Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6783,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3198⟩,⟨⟨Z800,Z4452,Z800,Z800⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨Z2593,(R (R Z6955 u6 6) u70 70),Z2593,Z2593⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z4904,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1962 37),Z6010,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7369,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z4080,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1355,Z5065,Z1355,Z1355⟩,⟨(R u37 Z2284 37),Z6510,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7760,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z713,Z4290,Z713,Z713⟩,⟨Z1513,Z5197,Z1513,Z1513⟩,⟨(R u44 Z2452 44),Z6872,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3239⟩,⟨⟨(R u1 Z842 1),Z4520,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1659,(R Z5491 u112 112),Z1659,Z1659⟩,⟨Z2644,(R (R Z6984 u6 6) u70 70),Z2644,Z2644⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1108 24),Z4941,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2106 121),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7463,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4132,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z5088,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨(R u57 Z3110 57),Z7786,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z752,(R Z4332 u36 36),Z752,Z752⟩,⟨Z1536,Z5355,Z1536,Z1536⟩,⟨Z2551,(R (R Z6917 u6 6) u70 70),Z2551,Z2551⟩,(R u56 Z3269 56)⟩,⟨⟨Z910,(R Z4566 u36 36),Z910,Z910⟩,⟨Z1754,(R Z5608 u36 36),Z1754,Z1754⟩,⟨Z2682,(R (R Z7003 u6 6) u70 70),Z2682,Z2682⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,(R Z4584 u36 36),Z920,Z920⟩,⟨(R Z1763 u102 102),(R Z5691 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2693,(R (R Z7008 u6 6) u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z185 72),Z3775,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4946,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2128 44),(R (R Z6063 u6 6) u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2923 57),Z7474,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z572 44),Z4146,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),Z6610,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),Z7805,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z758,Z4352,Z758,Z758⟩,⟨Z1541,Z5367,Z1541,Z1541⟩,⟨Z2561,(R (R Z6923 u6 6) u70 70),Z2561,Z2561⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,(R Z5763 u36 36),Z1848,Z1848⟩,⟨(R u101 Z2740 101),(R (R Z7031 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3841,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1199 u88 88),Z4980,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2196,(R (R Z6092 u6 6) u70 70),Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7530,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4192,Z621,Z621⟩,⟨Z1446,Z5125,Z1446,Z1446⟩,⟨Z2403,(R (R Z6721 u6 6) u70 70),Z2403,Z2403⟩,⟨Z3182,Z7851,Z3182,Z3182⟩⟩,⟨⟨Z780,Z4416,Z780,Z780⟩,⟨(R u27 Z1572 27),(R Z5398 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,(R (R Z6942 u6 6) u70 70),Z2582,Z2582⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1008 24),Z4686,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1885 37),(R (R Z5955 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2807 56),Z7143,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3914,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5022 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),Z6372,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),Z7738,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z675,Z4264,Z675,Z675⟩,⟨Z1502,(R Z5165 u112 112),Z1502,Z1502⟩,⟨(R u44 Z2441 44),Z6805,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3203⟩,⟨⟨(R u72 Z808 72),Z4472,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1635,Z5456,Z1635,Z1635⟩,⟨Z2621,(R (R (R Z6961 u6 6) u70 70) u85 85),Z2621,Z2621⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1065,Z4910,Z1065,Z1065⟩,⟨(R u37 Z1973 37),Z6026,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7394,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4094 u112 112),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1378 91),Z5074,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6546,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,Z7765,Z3074,Z3074⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4308,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1519,Z5221,Z1519,Z1519⟩,⟨(R u57 Z2493 57),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3251⟩,⟨⟨Z883,Z4532,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5542 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2652 56),(R (R Z6990 u6 6) u70 70),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,(R Z4596 u112 112),Z925,Z925⟩,⟨(R Z1788 u36 36),Z5720,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7013 u6 6) u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3784,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1151 24),Z4952,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u10 Z2135 10),(R (R Z6070 u6 6) u70 70),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2932 121),Z7485,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4154,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1403 27),Z5099,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,Z6666,Z2365,Z2365⟩,⟨(R u121 Z3144 121),Z7810,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,Z4372,Z764,Z764⟩,⟨Z1545,(R (R Z5375 u36 36) u112 112),Z1545,Z1545⟩,⟨Z2565,(R (R Z6928 u6 6) u70 70),Z2565,Z2565⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1856,(R Z5780 u36 36),Z1856,Z1856⟩,⟨(R u56 Z2766 56),(R (R Z7035 u6 6) u70 70),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u72 Z388 72),Z3861,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u24 Z1206 24),Z4999,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2214,(R (R Z6100 u6 6) u70 70),Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R Z7591 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z643,Z4212,Z643,Z643⟩,⟨Z1461,Z5136,Z1461,Z1461⟩,⟨Z2424,(R (R Z6726 u6 6) u70 70),Z2424,Z2424⟩,Z3188⟩,⟨⟨Z787,Z4428,Z787,Z787⟩,⟨(R u91 Z1586 91),Z5405,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,(R (R (R Z6946 u6 6) u70 70) u85 85),Z2586,Z2586⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z4700,Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5974,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,Z7170,Z2832,Z2832⟩⟩,⟨⟨(R u10 Z462 10),Z4056,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1318,(R Z5039 u112 112),Z1318,Z1318⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6398,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7743,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4272,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1506,(R Z5177 u112 112),Z1506,Z1506⟩,⟨Z2445,Z6845,Z2445,Z2445⟩,Z3207⟩,⟨⟨(R u72 Z817 72),(R Z4488 u112 112),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1651,(R Z5464 u36 36),Z1651,Z1651⟩,⟨Z2630,(R (R (R Z6966 u6 6) u70 70) u85 85),Z2630,Z2630⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨(R (R (R (R Z2058 u102 102) u103 103) u112 112) u120 120),(R (R Z6032 u6 6) u70 70),(R (R (R (R Z2058 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2058 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7439,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R Z5078 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z6556,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),Z7771,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z733,Z4318,Z733,Z733⟩,⟨Z1529,(R Z5317 u36 36),Z1529,Z1529⟩,⟨(R u121 Z2519 121),(R (R Z6893 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3259⟩,⟨⟨Z898,Z4546,Z898,Z898⟩,⟨Z1712,(R Z5570 u112 112),Z1712,Z1712⟩,⟨(R u56 Z2660 56),(R (R Z6995 u6 6) u70 70),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z4610,Z929,Z929⟩,⟨Z1811,(R Z5735 u112 112),Z1811,Z1811⟩,⟨(R u37 Z2710 37),(R (R Z7023 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3791,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1158 24),Z4957,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6080 u6 6) u70 70),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2936 121),(R Z7493 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z608,(R Z4164 u112 112),Z608,Z608⟩,⟨(R u91 Z1423 91),Z5112,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6698,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3158,Z7814,Z3158,Z3158⟩⟩,⟨⟨Z771,Z4388,Z771,Z771⟩,⟨Z1549,(R Z5380 u36 36),Z1549,Z1549⟩,⟨Z2571,(R (R Z6932 u6 6) u70 70),Z2571,Z2571⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u91 Z982 91),(R Z4662 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1865 u108 108),(R Z5820 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2788,Z7066,Z2788,Z2788⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z3875,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5006,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2221 u108 108),Z6160,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),(R Z7608 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,(R Z4228 u112 112),Z665,Z665⟩,⟨Z1489,Z5145,Z1489,Z1489⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6730 u6 6) u70 70),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3195⟩,⟨⟨Z796,(R Z4444 u112 112),Z796,Z796⟩,⟨(R u91 Z1596 91),Z5431,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2590,(R (R Z6951 u6 6) u70 70),Z2590,Z2590⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z4724,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1959 37),Z5992,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,Z7352,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z471 10),Z4068,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1344,Z5048,Z1344,Z1344⟩,⟨Z2276,(R Z6442 u85 85),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7756,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z700,Z4284,Z700,Z700⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨Z2449,Z6860,Z2449,Z2449⟩,Z3211⟩,⟨⟨(R u1 Z833 1),Z4506,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1656 u88 88),Z5478,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2639,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2639,Z2639⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1100,(R Z4930 u112 112),Z1100,Z1100⟩,⟨(R u121 Z2096 121),(R (R Z6044 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7449,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4126,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨(R Z3103 u108 108),Z7775,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z747,Z4326,Z747,Z747⟩,⟨Z1533,(R Z5333 u112 112),Z1533,Z1533⟩,⟨(R u121 Z2532 121),(R (R Z6898 u6 6) u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3264⟩,⟨⟨Z906,(R Z4556 u36 36),Z906,Z906⟩,⟨(R Z1737 u38 38),Z5599,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2676,(R (R Z6999 u6 6) u70 70),Z2676,Z2676⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4620,Z933,Z933⟩,⟨Z1815,Z5751,Z1815,Z1815⟩,⟨(R u101 Z2729 101),(R (R Z7027 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3829,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4963,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6086 u6 6) u70 70),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),Z7522,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4178,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),(R Z5117 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R (R Z6716 u6 6) u70 70),Z2388,Z2388⟩,⟨Z3177,Z7836,Z3177,Z3177⟩⟩,⟨⟨Z775,(R Z4396 u112 112),Z775,Z775⟩,⟨(R u27 Z1559 27),Z5388,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,(R (R Z6937 u6 6) u70 70),Z2578,Z2578⟩,Z3294⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3642,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u24 Z1001 24),(R Z4672 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1870 u108 108),Z5854,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7127,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5013 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),Z6358,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),Z7693,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z670,Z4253,Z670,Z670⟩,⟨(R Z1498 u85 85),(R Z5152 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,Z6792,Z2437,Z2437⟩,Z3199⟩,⟨⟨(R Z801 u8 8),Z4460,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u24 Z1620 24),Z5443,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2594,(R (R Z6956 u6 6) u70 70),Z2594,Z2594⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z4905,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1969 37),Z6014,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7372,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4084 u36 36),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1356 u74 74),(R Z5066 u112 112),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2285 37),Z6526,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7761,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4292,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1514,(R Z5201 u112 112),Z1514,Z1514⟩,⟨(R u44 Z2453 44),Z6880,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3240⟩,⟨⟨(R u1 Z849 1),Z4524,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5493 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,(R (R Z6986 u6 6) u70 70),Z2646,Z2646⟩,Z3445⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3756,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1110 24),(R Z4942 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2109 121),(R (R Z6058 u6 6) u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7464,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4138,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z5089,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨(R u57 Z3112 57),Z7792,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z753,Z4336,Z753,Z753⟩,⟨Z1537,(R Z5356 u112 112),Z1537,Z1537⟩,⟨Z2553,(R (R Z6918 u6 6) u70 70),Z2553,Z2553⟩,Z3270⟩,⟨⟨Z913,(R Z4568 u36 36),Z913,Z913⟩,⟨(R Z1759 u102 102),(R Z5636 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2683,(R (R Z7004 u6 6) u70 70),Z2683,Z2683⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R Z4588 u36 36),Z921,Z921⟩,⟨Z1765,(R Z5708 u36 36),Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R (R Z7010 u6 6) u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3776,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4947,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2129 44),(R (R Z6066 u6 6) u70 70),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4148,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1398 27),Z5094,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),Z6616,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),Z7807,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z759,Z4360,Z759,Z759⟩,⟨Z1542,Z5372,Z1542,Z1542⟩,⟨Z2562,(R (R Z6924 u6 6) u70 70),Z2562,Z2562⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),Z4632,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1850,(R Z5765 u36 36),Z1850,Z1850⟩,⟨(R Z2748 u85 85),(R (R Z7032 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1202 24),Z4991,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2207,(R (R Z6094 u6 6) u70 70),Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7540,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,Z4198,Z639,Z639⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨Z2404,(R (R Z6722 u6 6) u70 70),Z2404,Z2404⟩,Z3184⟩,⟨⟨Z781,Z4420,Z781,Z781⟩,⟨(R u91 Z1580 91),(R Z5400 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2583,(R (R Z6943 u6 6) u70 70),Z2583,Z2583⟩,(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4688,Z1018,Z1018⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5956 u6 6) u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2811 56),Z7160,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5026,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),Z6386,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),Z7739,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4266,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨(R u44 Z2442 44),(R Z6812 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3204⟩,⟨⟨Z809,(R Z4476 u36 36),Z809,Z809⟩,⟨Z1642,(R Z5457 u112 112),Z1642,Z1642⟩,⟨Z2623,(R (R (R Z6962 u6 6) u70 70) u85 85),Z2623,Z2623⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1066,(R Z4911 u36 36),Z1066,Z1066⟩,⟨(R u37 Z1974 37),(R (R Z6029 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7401,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4096 u112 112),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1379 91),Z5075,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6550,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3089,Z7766,Z3089,Z3089⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨Z1520,(R Z5261 u112 112),Z1520,Z1520⟩,⟨(R u57 Z2499 57),(R (R Z6890 u6 6) u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3253⟩,⟨⟨Z887,Z4536,Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5544 u36 36) u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2654 56),(R (R Z6991 u6 6) u70 70),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z4598,Z926,Z926⟩,⟨Z1799,(R Z5725 u112 112),Z1799,Z1799⟩,⟨(R Z2699 u120 120),(R (R Z7014 u6 6) u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3786,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1152 24),Z4953,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2148,(R (R Z6071 u6 6) u70 70),Z2148,Z2148⟩,⟨(R u121 Z2933 121),Z7487,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4156,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1404 27),Z5100,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6670,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7811,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z765,Z4380,Z765,Z765⟩,⟨Z1546,(R Z5376 u36 36),Z1546,Z1546⟩,⟨Z2567,(R (R Z6929 u6 6) u70 70),Z2567,Z2567⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),(R Z4650 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1857,(R Z5789 u112 112),Z1857,Z1857⟩,⟨(R u56 Z2768 56),(R (R Z7036 u6 6) u70 70),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u72 Z397 72),Z3866,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5002 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2217 u108 108),Z6138,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7593 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z644,(R Z4216 u36 36),Z644,Z644⟩,⟨Z1470,(R Z5138 u36 36),Z1470,Z1470⟩,⟨Z2427,(R (R Z6727 u6 6) u70 70),Z2427,Z2427⟩,Z3192⟩,⟨⟨Z789,(R Z4432 u36 36),Z789,Z789⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,(R (R Z6948 u6 6) u70 70),Z2587,Z2587⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨(R u101 Z1902 101),(R Z5978 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2843,Z7171,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z463 10),Z4060,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u10 Z1321 10),(R Z5040 u112 112),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6410 u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7744,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4276 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1507,Z5180,Z1507,Z1507⟩,⟨(R u44 Z2446 44),Z6847,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3208⟩,⟨⟨(R u72 Z820 72),Z4490,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1653 u88 88),(R (R Z5466 u36 36) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2632,(R (R (R Z6967 u6 6) u70 70) u85 85),Z2632,Z2632⟩,Z3412⟩⟩,⟨⟨⟨Z139,Z3745,Z139,Z139⟩,⟨(R u24 Z1096 24),Z4922,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u57 Z2067 57),(R (R Z6038 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7444,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4110,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z5079,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z6558,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,Z7772,Z3100,Z3100⟩⟩,⟨⟨Z735,Z4320,Z735,Z735⟩,⟨Z1530,Z5318,Z1530,Z1530⟩,⟨(R u121 Z2523 121),(R (R Z6895 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3260⟩,⟨⟨Z901,Z4548,Z901,Z901⟩,⟨(R (R Z1733 u36 36) u38 38),Z5587,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2662,(R (R Z6996 u6 6) u70 70),Z2662,Z2662⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,Z4612,Z930,Z930⟩,⟨(R Z1812 u103 103),(R Z5736 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2716 37),(R (R Z7024 u6 6) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z300,Z3792,Z300,Z300⟩,⟨Z1164,Z4958,Z1164,Z1164⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6082 u6 6) u70 70),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2937 121),Z7512,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4166,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1424 91),Z5113,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),Z6700,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,Z7816,Z3172,Z3172⟩⟩,⟨⟨Z772,Z4390,Z772,Z772⟩,⟨Z1551,Z5382,Z1551,Z1551⟩,⟨Z2573,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2573,Z2573⟩,Z3283⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3637,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z985,(R Z4664 u112 112),Z985,Z985⟩,⟨(R Z1866 u108 108),(R Z5850 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2797,Z7072,Z2797,Z2797⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z3876,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5010,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R Z7611 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z666,Z4230,Z666,Z666⟩,⟨(R Z1494 u85 85),Z5146,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6745,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3196⟩,⟨⟨(R Z798 u8 8),Z4446,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),Z5432,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2591,(R (R Z6953 u6 6) u70 70),Z2591,Z2591⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z4728,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1960 37),Z5994,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7357,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z472 10),Z4072,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1351,Z5062,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z6494,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7757,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z701,(R Z4286 u112 112),Z701,Z701⟩,⟨Z1511,Z5192,Z1511,Z1511⟩,⟨Z2450,Z6862,Z2450,Z2450⟩,Z3233⟩,⟨⟨(R u1 Z836 1),Z4512,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1657 u88 88),(R Z5481 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2641,(R (R Z6982 u6 6) u70 70),Z2641,Z2641⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1102,Z4937,Z1102,Z1102⟩,⟨(R u121 Z2100 121),(R (R Z6046 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2876 56),Z7450,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6566,Z2341,Z2341⟩,⟨Z3105,Z7782,Z3105,Z3105⟩⟩,⟨⟨Z749,Z4328,Z749,Z749⟩,⟨Z1534,(R Z5342 u36 36),Z1534,Z1534⟩,⟨Z2537,(R (R Z6899 u6 6) u70 70),Z2537,Z2537⟩,(R u56 Z3266 56)⟩,⟨⟨Z908,(R Z4560 u36 36),Z908,Z908⟩,⟨Z1752,(R Z5601 u112 112),Z1752,Z1752⟩,⟨Z2677,(R (R Z7000 u6 6) u70 70),Z2677,Z2677⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z4622 u112 112),Z934,Z934⟩,⟨(R Z1817 u103 103),Z5752,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2732 101),(R (R Z7028 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z326,Z3830,Z326,Z326⟩,⟨(R (R Z1196 u85 85) u88 88),Z4964,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2170,(R (R Z6087 u6 6) u70 70),Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7525,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4180,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1428 91),Z5118,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R (R Z6717 u6 6) u70 70),Z2389,Z2389⟩,⟨Z3178,Z7838,Z3178,Z3178⟩⟩,⟨⟨Z776,Z4398,Z776,Z776⟩,⟨(R u27 Z1560 27),(R Z5390 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2579,(R (R Z6938 u6 6) u70 70),Z2579,Z2579⟩,Z3297⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3644,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u24 Z1002 24),Z4676,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1878 37),Z5872,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2804 u102 102),Z7132,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3882,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5014 u36 36) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),Z6362,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z7696,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,Z4254,Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z5154 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,Z6795,Z2438,Z2438⟩,Z3200⟩,⟨⟨(R Z803 u8 8),Z4464,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u24 Z1621 24),(R Z5447 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2600,(R (R Z6957 u6 6) u70 70),Z2600,Z2600⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,Z4906,Z1051,Z1051⟩,⟨(R u37 Z1970 37),Z6016,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2858 u103 103),Z7376,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u10 Z481 10),Z4086,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1357 u74 74),Z5070,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),Z6534,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z7762,Z3052,Z3052⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4296,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1515,Z5208,Z1515,Z1515⟩,⟨(R u44 Z2454 44),(R (R Z6885 u6 6) u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3245⟩,⟨⟨(R u65 Z859 65),(R Z4526 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5507,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2647,(R (R Z6987 u6 6) u70 70),Z2647,Z2647⟩,Z3446⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3761,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1139,Z4943,Z1139,Z1139⟩,⟨Z2112,(R (R Z6060 u6 6) u70 70),Z2112,Z2112⟩,⟨(R u56 Z2880 56),Z7465,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z5090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z6588,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z7793,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z754,(R Z4344 u112 112),Z754,Z754⟩,⟨Z1538,(R Z5363 u36 36),Z1538,Z1538⟩,⟨Z2554,(R (R (R Z6919 u6 6) u70 70) u85 85),Z2554,Z2554⟩,Z3271⟩,⟨⟨Z914,(R Z4572 u36 36),Z914,Z914⟩,⟨(R Z1760 u102 102),(R Z5656 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2687,(R (R Z7005 u6 6) u70 70),Z2687,Z2687⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36163 ok36163)
