import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 711654512695427100) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620096901280) (lf 9298023803242437673012) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1117020816129425576) (lf 9445723834631716569100) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7379382255801213173892) (lf 3162463) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 125357748519012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1761367) (lf 98415686582284) (lf 1761367) (lf 1761367)) (node (lf 13577380159482921549904) (lf 1044923081459892256) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 7084360458003596869660) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 108863664291910) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 990900775847247920) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 1008913530995081268) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696718364) (lf 963880282695057448) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15772442787) (lf 990866690986868744) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 8781713137456840015942) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 756691608480841758) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764565946594) (lf 8781370839695903424538) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 774704907479523460) (lf 3457393) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 163834346455074) (lf 774704908015468568) (lf 163834346455074) (lf 163834346455074)) (node (lf 5839167513) (lf 1112519960179884058) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 891800692518862880) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1035935127148740636) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 1026930676673052700) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 999920075568562268) (lf 140202699612375) (lf 140202699612375)) (node (lf 68726792364093) (lf 140750105870396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 105014166282395) (lf 963877535526600768) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 864790096044884020) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081112293) (lf 8191048000041778364428) (lf 134706081112293) (lf 134706081112293)) (node (lf 8657838145) (lf 9445732885811436437596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3309885) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 102266125287482) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 8265105231896812109908) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 108861986488346) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3416479) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040452263) (lf 9150548914451132366872) (lf 16040452263) (lf 16040452263)) (node (lf 16846135515) (lf 1062939679261089828) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 9445777888822361391136) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 109964250382376) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 774711505487986718) (lf 12416524441) (lf 12416524441)) (node (lf 6510338081) (lf 8781343808202534502408) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527069) (lf 15972810832) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022470681) (lf 1008922877850550356) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341855) (lf 123158725492832) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 90169349013516) (lf 131407277777095) (lf 131407277777095)) (lf 3162371))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 1135006071808557108) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 1112497968739041288) (lf 7449862223) (lf 7449862223)) (node (lf 7449976881) (lf 1153006175592775706) (lf 7449976881) (lf 7449976881))) (node (node (lf 10537345157) (lf 107214464483380) (lf 10537345157) (lf 10537345157)) (node (lf 93091568025198314593337380) (lf 9150341751067296202780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492372788973043740) (lf 14765416540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 990882084149657636) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569869) (lf 123158389948512) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8412499016312405999656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 7305757404690416893960) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985967) (lf 140753461313646) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954589) (lf 1035953271707844708) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 1144037462198173792) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 127552744914956) (lf 66527500754985) (lf 66527500754985)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 810733704497758236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 1117020815994978472) (lf 8781695091172493295628) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 1008922874427998292) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052823) (lf 1044912086343639052) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8117414157129253093408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1062958375723958342) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 127550328799280) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832607389) (lf 1135014320561684532) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021045) (lf 1117002670025932840) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520101) (lf 1152996279988125704) (lf 59930162520101) (lf 59930162520101)) (node (lf 8658083937) (lf 1062970465587003472) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1116979578671136798) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490503816) (lf 9372081002112122585152) (lf 13490503816) (lf 13490503816)) (node (lf 139104127639781) (lf 8707601877799440515098) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828892453707908) (lf 3424627) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812884133) (lf 8264852997332330070040) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967253) (lf 98417028759584) (lf 8120967253) (lf 8120967253)) (node (lf 2007157) (lf 999887084515360800) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 878294296917508126) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 1044957171353976926) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768237) (lf 8781641074365243818044) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12819112095) (lf 1116999922857476160) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808194401697948) (lf 864793394579767354) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611234) (lf 9445426597056309575692) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358969569) (lf 8781713156148537688168) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 117659288076374) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 9298276029010826690656) (lf 1925315) (lf 1925315)) (node (lf 7449927727) (lf 127553684439066) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237139) (lf 3383707) (lf 1237139) (lf 1237139)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 14967070875) (lf 2023472) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 990882084149395492) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 1035935127954047016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1008900885134966814) (lf 1531963) (lf 1531963)) (node (lf 6510321745) (lf 8560009900915381501960) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131228) (lf 129757136912476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528793625) (lf 1135023667417153620) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 138551888281724) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526567) (lf 999876089398820876) (lf 131407143526567) (lf 131407143526567)) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503581351) (lf 1008908580776837178) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 1062947927477813256) (lf 14430150867) (lf 14430150867)) (node (lf 8657952817) (lf 8781641055673546145818) (lf 8657952817) (lf 8657952817))) (node (node (lf 14295441541) (lf 116561319952468) (lf 14295441541) (lf 14295441541)) (node (lf 12685090997) (lf 837764099160358940) (lf 12685090997) (lf 12685090997)) (node (lf 139103322218709) (lf 15570108467) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 8707863092075386617892) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914654638235) (lf 138551552737404) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 900818892795314216) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 9127460872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358756543) (lf 1062958370958999622) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677910161) (lf 1117019164512288870) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241696) (lf 9150395804158429397038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 891789697402585100) (lf 8121032745) (lf 8121032745)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 303139) (lf 954848892573876252) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 1135017069743407162) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909419) (lf 720660605996105754) (lf 909419) (lf 909419))) (node (node (lf 17985404941) (lf 3391845) (lf 17985404941) (lf 17985404941)) (node (lf 128105521160329) (lf 1008923973939626070) (lf 128105521160329) (lf 128105521160329)) (node (lf 122609976533143) (lf 1153019920293822476) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 108862389141536) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 107213927710748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 122057803939920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 1044957166320730160) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454295) (lf 954870335869190202) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557138605) (lf 9298185926231953539112) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918501) (lf 8781695088973470040072) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889590881) (lf 1071978764487606352) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 810740301567524904) (lf 125905692565667) (lf 125905692565667)) (node (lf 15570903176) (lf 1008923977697722454) (lf 15570903176) (lf 15570903176)) (node (lf 130307497500845) (lf 990876586591256602) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115996806) (lf 3408249) (lf 95668115996806) (lf 95668115996806)) (node (lf 129754989961380) (lf 8265006119719660945432) (lf 129754989961380) (lf 129754989961380)) (node (lf 1549304248956272724) (lf 1153057305031344160) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131061) (lf 1153009474127659040) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673615379) (lf 1116999920575774750) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639513) (lf 9150593952646429409308) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 76974940848136) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180221) (lf 127556637229126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076311) (lf 117661167542358) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564735) (lf 1135009372222488634) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 7305631306099873546252) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751809))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 136350985748600) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832738445) (lf 9372081032898448162936) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485231) (lf 891797393983979546) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 774711505353768988) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 13288128563) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 108862657576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 107214062059566) (lf 33537319477275) (lf 33537319477275)) (node (lf 8254873627) (lf 9298194927933650157598) (lf 8254873627) (lf 8254873627)) (node (lf 53332555735073) (lf 9127198728) (lf 53332555735073) (lf 53332555735073)) (node (lf 9335178535360133824700) (lf 129757271130206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625612834976808796184) (lf 1117010368419266646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 1035944474071318612) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 7305757406889440149516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227913))) (node (node (node (lf 110510650499205) (lf 3227993) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663461) (lf 109964048859200) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 1112477078286237708) (lf 14698569875) (lf 14698569875)) (node (lf 7315726385) (lf 8781695098869074690074) (lf 7315726385) (lf 7315726385))) (node (node (lf 954848893111255172) (lf 126456924602470) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 134702859460773) (lf 1008900885000749084) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053717709) (lf 15838576691) (lf 139103053717709) (lf 139103053717709)) (node (lf 1153058410315284664) (lf 655408) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345243) (lf 1035935128356700206) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860085) (lf 7084387486198430908456) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 129751499767816) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 8560280150977884684358) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677893785) (lf 1144050657881211000) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 9298023799943902789678) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835915977) (lf 9445624755439914237964) (lf 136904835915977) (lf 136904835915977)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1035913685866692636) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520135) (lf 1008916280579457088) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 720660608143589402) (lf 15906726115) (lf 15906726115))) (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962468488) (lf 1135033559599251558) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553853078) (lf 16577151002) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 127554087092256) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 109964250284060) (lf 3825475609) (lf 3825475609)) (node (lf 2023575) (lf 9150449837458353291292) (lf 2023575) (lf 2023575)) (node (lf 123710025195679) (lf 130853897093200) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10551960982613844549654) (lf 1135014320964337722) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 139101174472877) (lf 837765199745728558) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418583777316) (lf 84671790792716) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70926889394241) (lf 1071986461069115472) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 125905692598437) (lf 1008898685172187176) (lf 125905692598437) (lf 125905692598437)) (node (lf 745539) (lf 1035953272043389028) (lf 745539) (lf 745539)) (node (lf 1067481769849749676) (lf 8117414153830718210074) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11678236806) (lf 3187075) (lf 11678236806) (lf 11678236806)) (node (lf 1062952877763625100) (lf 7896161310237346398232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241869851) (lf 98417297195044) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 9445723845626832846880) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426366930962) (lf 107213927809064) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 84671522357256) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 14764703824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966579351) (lf 136352865214584) (lf 14966579351) (lf 14966579351)) (node (lf 4228341807) (lf 1135012670757371968) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124410560))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 1135002773273673774) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 806234502379896840) (lf 6376005711) (lf 6376005711)) (node (lf 139654017663150) (lf 999883785980477466) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14295441555) (lf 107212988088350) (lf 14295441555) (lf 14295441555)) (node (lf 1532083) (lf 7822176177757792567324) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 655411) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 127554355527716) (lf 974951) (lf 974951))) (node (node (lf 51131384569883) (lf 107215270019136) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 864785697729937448) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 1044909887320358920) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634747998) (lf 130857453863016) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10625756967207516209176) (lf 1035951072684589152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356162593) (lf 1008923975818674262) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 108861046964236) (lf 66527500755045) (lf 66527500755045)) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3244381) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 1135012668878323776) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852499029) (lf 12013633548) (lf 7852499029) (lf 7852499029)) (node (lf 8657903697) (lf 10737811488) (lf 8657903697) (lf 8657903697))) (node (node (lf 954862087519273092) (lf 878287699444989976) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 466983) (lf 1135001674567352348) (lf 466983) (lf 466983)) (node (lf 9298167940976811344076) (lf 15973376110) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 15838576688) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805813389) (lf 878304193998700596) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 9150422822457658785832) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 8117459179931387346952) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 8707863110767084290118) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454621) (lf 94568201715736) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 900822192135553076) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835899561) (lf 1152998479011381260) (lf 136904835899561) (lf 136904835899561)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 756690508969213980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 581699) (lf 1135017069340753972) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 8560289126291302236172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 3211615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 126457260146790) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6376054867) (lf 990890333708189708) (lf 6376054867) (lf 6376054867)) (node (lf 13577380159482921549872) (lf 1062937480237809696) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 900818891990007836) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 999907980940656710) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 999907975236206640) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 1026927929504596020) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 1008916278968844328) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 999873890375827464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658083961) (lf 9445795924111591833670) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 10773132748219717271556) (lf 783713206245113886) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575395639430) (lf 9371954901322555981888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 738675004505620506) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 163834346553390) (lf 6862891440528599253016) (lf 163834346553390) (lf 163834346553390)) (node (lf 8120967255) (lf 806234503990509600) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 8117459193125526880288) (lf 1859763) (lf 1859763))) (node (node (lf 10805780617) (lf 1116999920441557020) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 1035937875927810076) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 1044956071842349148) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658419804) (lf 8560181066288524214332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606352326811) (lf 1008913531800387648) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905906333) (lf 109963243782196) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132901) (lf 8559982881516640485388) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002361) (lf 8707908158857985982556) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 105564660170816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794253) (lf 9150548947436481200212) (lf 1794253) (lf 1794253)) (node (lf 7449960551) (lf 10335420442) (lf 7449960551) (lf 7449960551))) (node (node (lf 87970662154376) (lf 3441021) (lf 87970662154376) (lf 87970662154376)) (node (lf 16040583343) (lf 9150593950447406153752) (lf 16040583343) (lf 16040583343)) (node (lf 14832853147) (lf 1062947929356861476) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 11006246948) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 963877533915988008) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 7822176178857304195102) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 720650710391455752) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 17180917840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749213) (lf 1026937276360065108) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 125357748748388) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 9395634188) (lf 131407277777063) (lf 131407277777063)) (lf 3227907))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419427) (lf 864793392700719162) (lf 11745419427) (lf 11745419427)) (node (lf 6510223439) (lf 98415418146824) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 8191345245313766752282) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147990681) (lf 107214867136570) (lf 12147990681) (lf 12147990681)) (node (lf 11363716799950966136882) (lf 9371702679952213475356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890978005) (lf 16577691740) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 999889283538616356) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958042) (lf 125357413204068) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 9297942731852075089960) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474209) (lf 8117414143935113560072) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985951) (lf 990900775847329862) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357598865) (lf 1117018065000661092) (lf 88521357598865) (lf 88521357598865)) (node (lf 35737953509409) (lf 1144050656337707128) (lf 35737953509409) (lf 35737953509409)) (node (lf 8121032805) (lf 129751768203276) (lf 8121032805) (lf 8121032805)) (lf 3326221)))) (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 8265006124671624741008) (lf 837755302262030364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 8412580091001303466042) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 9445777877827245113356) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 1035944472192270420) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609976631495) (lf 1044933529236733964) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 8560136014899087638560) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 900822190524940316) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1112518863621029958) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 999920069864292400) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730829) (lf 1144021519816441908) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 1135017068535447592) (lf 103916399599773) (lf 103916399599773)) (node (lf 64328745951333) (lf 8560280116893024223240) (lf 64328745951333) (lf 64328745951333)) (node (lf 8658083905) (lf 1071977664975962192) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1134993977180651550) (lf 99517145063587) (lf 99517145063587)) (node (lf 127556839325832) (lf 1008922878186094676) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 10335158298) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671497351) (lf 3539315) (lf 10671497351) (lf 10671497351)) (node (lf 130303739076749) (lf 954857689203769368) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510256153) (lf 87968916832288) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 1044923081460154400) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 878307491057238046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 1153049059969204328) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768221) (lf 13288210502) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14966595743) (lf 1135014321366990912) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808194401632412) (lf 109963646435386) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074085041039229092) (lf 720652909414711308) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969537) (lf 9445804950002544263272) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 123156846215264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 9372063005305799114848) (lf 1925339) (lf 1925339)) (node (lf 8523735087) (lf 129752707727386) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269907) (lf 3408255) (lf 1269907) (lf 1269907)) (node (lf 4362477615) (lf 8264852999531353325596) (lf 4362477615) (lf 4362477615)) (node (lf 14698569883) (lf 135805658841136) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 999889283538354212) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 1116999921246863400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228358203) (lf 1144008873956327454) (lf 4228358203) (lf 4228358203)) (node (lf 8657838173) (lf 8781370829800298774536) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131196) (lf 130856648556636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293663) (lf 1008923977362178134) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 139651399909502) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1044912086343614476) (lf 131407143297191) (lf 131407143297191)) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 3260753) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503515783) (lf 1116994971833925690) (lf 15503515783) (lf 15503515783)) (node (lf 14698586323) (lf 1153019920025387016) (lf 14698586323) (lf 14698586323)) (node (lf 7449747505) (lf 9445723842328297963546) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295670937) (lf 117660831580246) (lf 14295670937) (lf 14295670937)) (node (lf 12416622757) (lf 864785696924631068) (lf 12416622757) (lf 12416622757)) (node (lf 123709890928797) (lf 15570722920) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 8781713118765142343716) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682651) (lf 139651064365182) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 8412526037910170271784) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589668512) (lf 120955406614536) (lf 140752589668512) (lf 140752589668512)) (node (lf 140204578824415) (lf 1071965570347958342) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954577) (lf 1135033563021803622) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268019740704) (lf 9297969756748374245422) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 8117459182130410602508) (lf 136904835916005) (lf 136904835916005)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 319523) (lf 963856091828633628) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 8486457139288823463994) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 876643) (lf 6936696432321592819738) (lf 876643) (lf 876643))) (node (node (lf 147336437276676) (lf 3424613) (lf 147336437276676) (lf 147336437276676)) (node (lf 828755251310133384) (lf 1144031962760986710) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1108007568553951430) (lf 1153057303689166860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 10738073632) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 878300893853155356) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 135804584968272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 108864268189756) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 1008913531397734458) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138589) (lf 9150620980841263448104) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604257418583777378) (lf 5903651734897633214476) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590849) (lf 1153043558988234832) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 837761899331797032) (lf 125906229436579) (lf 125906229436579)) (node (lf 647235) (lf 1117010368754810966) (lf 647235) (lf 647235)) (node (lf 139104127393965) (lf 999883785980215322) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10604380294) (lf 3424633) (lf 10604380294) (lf 10604380294)) (node (lf 129753983254668) (lf 963880281621315608) (lf 129753983254668) (lf 129753983254668)) (node (lf 1549304248956272664) (lf 846775147242684452) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566565) (lf 8191345248612301635616) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404224882845128286226) (lf 1135014319085289502) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 129755660517446) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12819095707) (lf 123158725681248) (lf 12819095707) (lf 12819095707)) (node (lf 4362592315) (lf 109964049088576) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611172) (lf 720652911562194956) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224555201))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 138550009004156) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 1112466082901360648) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452463) (lf 8560181047596826542106) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 6862945485923151052828) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 13289021510) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298276040562678857908) (lf 11006509092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129505521691) (lf 107214464712756) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9372080983420424912926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 891787497708060680) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872510601273245884) (lf 130856782774366) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756950164884652056) (lf 1135024766928781398) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 1117009267364134996) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 8117414146134136815628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260681))) (node (node (node (lf 92919001325701) (lf 3277145) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663433) (lf 1008911879311720512) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 135799081664524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936465) (lf 9445777885523826507802) (lf 8657936465) (lf 8657936465))) (node (node (lf 954862087519273106) (lf 136352529252472) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16443220149) (lf 1026915283510263836) (lf 16443220149) (lf 16443220149)) (node (lf 121510330736797) (lf 15839158380) (lf 121510330736797) (lf 121510330736797)) (node (lf 1121531563521933496) (lf 14764703792) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186381) (lf 1116999921649516590) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 900822191330246696) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181475939) (lf 130851011411976) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 8707854103567829532742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863938201) (lf 1144052856904466556) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728441) (lf 9298194936729743179822) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835915945) (lf 990868890010124300) (lf 136904835915945) (lf 136904835915945)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1116978479159509020) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 8265096213702441074752) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 8117288053041151606810) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936279962452104) (lf 1135043455203901560) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9076798001593970114710) (lf 891811142845382682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 129753110380576) (lf 2056419) (lf 2056419))) (node (node (lf 3825410057) (lf 954870333855924252) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 135805658841168) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 127555966140476) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 864786797510000686) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132963) (lf 7305604284502109274124) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658034785) (lf 1153051255569743952) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 1134999474738790440) (lf 125906229469349) (lf 125906229469349)) (node (lf 876611) (lf 1117018065336205412) (lf 876611) (lf 876611)) (node (lf 1135037413930401964) (lf 8560136011600552755226) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 8265096191712208519192) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 135800692539428) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 9445732852826087604256) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501148690) (lf 878297596123529256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526441) (lf 9371981903129110954012) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051105) (lf 7305604282303086018568) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 14898937936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966841503) (lf 138551888470140) (lf 14966841503) (lf 14966841503)) (node (lf 4228341791) (lf 1144019870012129344) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8707583855704349605900) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124213952))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 837768496401563700) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 846775145363636232) (lf 7449747535) (lf 7449747535)) (node (lf 139654017630382) (lf 1044919782925271066) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12147990675) (lf 107213659177000) (lf 12147990675) (lf 12147990675)) (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 1466448) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 129753378816036) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477261) (lf 13423370412) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528610971) (lf 109962706878504) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010214945) (lf 1062924286098276360) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 140753058660456) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357631641) (lf 1117015865977405536) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862583857) (lf 1144031964640034902) (lf 70922862583857) (lf 70922862583857)) (node (lf 57731273498665) (lf 9395896332) (lf 57731273498665) (lf 57731273498665)) (lf 3195149))) (node (node (node (lf 110512261177481) (lf 3277149) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 1144019868133081152) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804051) (lf 9396215820) (lf 14832804051) (lf 14832804051)) (node (lf 8657903665) (lf 87966299324448) (lf 8657903665) (lf 8657903665))) (node (node (lf 1237015) (lf 107213927677976) (lf 1237015) (lf 1237015)) (node (lf 516135) (lf 1144008873822109724) (lf 516135) (lf 516135)) (node (lf 8265136760400524181660) (lf 16577839214) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615723) (lf 15972810800) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684894365) (lf 878307492533633076) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 9297996775047603634216) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 8560181037701221892104) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8781650087062056714310) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677861009) (lf 810731505474502680) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231151800) (lf 8264979113515059462196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474212521) (lf 8191345237617185357836) (lf 128108474212521) (lf 128108474212521)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 94568470151196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 811075) (lf 9298167918430513791028) (lf 811075) (lf 811075)) (node (lf 9150634525732254580904) (lf 8781650055176219508748) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 3244383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 136352864796792) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839151175) (lf 999897532962947084) (lf 5839151175) (lf 5839151175)) (node (lf 958563) (lf 1071944679626768416) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 9150395794262824747036) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1044943977214443590) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1044943972181000240) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861581) (lf 1035935128759353396) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 1026930677478359080) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 1062924286098538504) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 999920069864292432) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 963857191340261406) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 9298276011418640646208) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 90170288537626) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 163834346553378) (lf 7084252369413516525592) (lf 163834346553378) (lf 163834346553378)) (node (lf 6510272537) (lf 12013797408) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 8707755003485306273824) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 1135014318951071772) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 1117002669220626460) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 1112516666074136668) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658419772) (lf 8707755018878469062716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805829783) (lf 1026927930309902400) (lf 10805829783) (lf 10805829783)) (node (lf 7084401006900703232156) (lf 1008905284121002036) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134705812644005) (lf 8707556834106585333772) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002337) (lf 9445777921807710224476) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 13423181968) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 9150593983432754987092) (lf 1925325) (lf 1925325)) (node (lf 8523735147) (lf 120956614574106) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 130854635823270) (lf 774706007795548188) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967070931) (lf 1071955128611618852) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 891802890870849572) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1008913530189774888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 864785697058848798) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 87970057289736) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 122060555403356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53328528793629) (lf 1035944475614822484) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 126457260376166) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 891789696731316236) (lf 128108608413863) (lf 128108608413863)) (lf 3318163))) (node (node (node (lf 1188972293469052932) (lf 3178833) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15503515811) (lf 109963646206010) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 135798813491208) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449944113) (lf 8560280126788628873242) (lf 7449944113) (lf 7449944113))) (node (node (lf 14295474329) (lf 107215269789760) (lf 14295474329) (lf 14295474329)) (node (lf 11363716797751741530148) (lf 783720903631814684) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218715) (lf 14899634270) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 1071946878650286116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813403) (lf 126456924831846) (lf 10805813403) (lf 10805813403)) (node (lf 1126004372998078618) (lf 6862999535715749363752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668572) (lf 8560136001704948105224) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887647) (lf 999907975236288582) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 1135032463510175844) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 1144052855360962684) (lf 70922862469153) (lf 70922862469153)) (node (lf 7047258153) (lf 130851279847436) (lf 7047258153) (lf 7047258153)) (lf 3162395)))) (node (node (node (node (lf 548871) (lf 3408169) (lf 548871) (lf 548871)) (node (lf 8265006124671490523280) (lf 864776900026302492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 954873084648259642) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8781713105571002810380) (lf 7449976939) (lf 7449976939))) (node (node (lf 147336437276676) (lf 3309923) (lf 147336437276676) (lf 147336437276676)) (node (lf 128105521160357) (lf 1135023663994601556) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609976631447) (lf 1044912087350706188) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 8707709967489032486944) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 7822257242551085383708) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1112519963132674118) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 1044956066809086000) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021037) (lf 8486529186987256873000) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 8707854069482969071624) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023611969) (lf 1153042459476590672) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 1144001176435408926) (lf 125905424130211) (lf 125905424130211)) (node (lf 127556839325832) (lf 1026937276695609428) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590605) (lf 891797393312710682) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239175) (lf 3252619) (lf 11745239175) (lf 11745239175)) (node (lf 130304812884109) (lf 1008900884732313624) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120868889) (lf 135800424103968) (lf 8120868889) (lf 8120868889)) (node (lf 8121131109) (lf 1062937480238071840) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 963877533244899358) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 8265105201110486532124) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479582) (lf 1153057310265835630) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224768189) (lf 120959567364166) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365609119) (lf 1144021520621748288) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298010295745849426076) (lf 954865387127341114) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1062977070778040484) (lf 6936696424625011425292) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358772929))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 125355869470820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128657491853506) (lf 9150621013826612281444) (lf 128657491853506) (lf 128657491853506)) (node (lf 69826438291503) (lf 130852219371546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1728659) (lf 3441023) (lf 1728659) (lf 1728659)) (node (lf 4362477609) (lf 9150296715071022415900) (lf 4362477609) (lf 4362477609)) (node (lf 16846119067) (lf 12617932860) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 1062939679261065252) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 4094124059) (lf 9297942726354516951070) (lf 4094124059) (lf 4094124059)) (node (lf 6510321697) (lf 90169080578056) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345000124) (lf 140752253354076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342732825) (lf 1026938375871692886) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 1008922876307046484) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 1071933684510490636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178761))) (node (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 1135009370343440442) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 806229005090111500) (lf 14698602707) (lf 14698602707)) (node (lf 8657936489) (lf 8560289133987883630618) (lf 8657936489) (lf 8657936489))) (node (node (lf 14295670941) (lf 123158389719136) (lf 14295670941) (lf 14295670941)) (node (lf 16443187381) (lf 109962706780188) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218701) (lf 15570231400) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 12616958000) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361549) (lf 878307492130979886) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 9150395800859894513704) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589652128) (lf 122054918258696) (lf 140752589652128) (lf 140752589652128)) (node (lf 140204578824383) (lf 1153030364848586822) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744829) (lf 9150422825756193669166) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608659657) (lf 8191246158425383026700) (lf 128108608659657) (lf 128108608659657)) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 811043) (lf 1008892088102420508) (lf 811043) (lf 811043)) (node (lf 12027736550504384708614) (lf 9150539925943575281722) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1007723) (lf 87971265249306) (lf 1007723) (lf 1007723))) (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 1135030261064368224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1108007568553951382) (lf 806234503587856410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 120957017227296) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 878304192388087836) (lf 2214797335) (lf 2214797335)) (node (lf 1368215) (lf 900825489059872796) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 129754385449040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727732019293) (lf 12617121852) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915351) (lf 1035935129162006586) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 9298194933431208296488) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280612) (lf 693631311650439180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8658067553) (lf 1071984262045827152) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122437) (lf 3522871) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 864783497096069160) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 1117015866312949856) (lf 745551) (lf 745551)) (node (lf 1135037413930598604) (lf 1044919782925008922) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11678122118) (lf 3449251) (lf 11678122118) (lf 11678122118)) (node (lf 129754989961356) (lf 1008916277895102488) (lf 129754989961356) (lf 129754989961356)) (node (lf 1794139) (lf 12013830180) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 8560280130087163756576) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404368998033204142098) (lf 1144021518340046878) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 8781280757807751200776) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 130855172161606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14966579355) (lf 125357748936804) (lf 14966579355) (lf 14966579355)) (node (lf 4362592287) (lf 1008911881190768704) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8117288045344570212364) (lf 1892455) (lf 1892455)) (lf 141303956119745))) (node (node (node (lf 13355901063) (lf 3260743) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 139649520631934) (lf 3154452519) (lf 3154452519)) (node (lf 129757137707148) (lf 806229004821676040) (lf 129757137707148) (lf 129757137707148)) (node (lf 139654017663206) (lf 8707755000186771390490) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10537345171) (lf 107212585435160) (lf 10537345171) (lf 10537345171)) (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 13288529990) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 120957285662756) (lf 991351) (lf 991351))) (node (node (lf 33537051025421) (lf 107214867365946) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 783720904437121064) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838161) (lf 990866690986606600) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 140752387571806) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225564) (lf 1144031966183538774) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 1135023665873649748) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 8560136003903971360780) (lf 1908841) (lf 1908841)) (lf 3293449))) (node (node (node (lf 110511187370117) (lf 3178845) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 1026926277821235264) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 1112492471449255948) (lf 1744981) (lf 1744981)) (node (lf 8657936433) (lf 738678303040503840) (lf 8657936433) (lf 8657936433))) (node (node (lf 954862087250788484) (lf 138551552508028) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16443154597) (lf 1035922482765021212) (lf 16443154597) (lf 16443154597)) (node (lf 139103053717661) (lf 15838666860) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 14898937904) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 7822257249148155150376) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181492323) (lf 140746616209416) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 9445723866517553774662) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677893777) (lf 702645114417414168) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728417) (lf 9298276001523035996206) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608430249) (lf 1062926485121794060) (lf 128108608430249) (lf 128108608430249)) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 1017911383462019235) (lf 1134992877669023772) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 963880284776317062) (lf 8265105220901695832128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943843) (lf 8560009910810986151962) (lf 16040943843) (lf 16040943843))) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (node (lf 7181131823) (lf 1144050654458658936) (lf 7181131823) (lf 7181131823)) (node (lf 6510272597) (lf 1112511164086730778) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 130852622024736) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 963877533110681628) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 954873082634993692) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 140749501890640) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366077) (lf 129754989428796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357615255) (lf 109964250579008) (lf 88521357615255) (lf 88521357615255)) (node (lf 103915996946589) (lf 109962841129006) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108474425509) (lf 693631313797922828) (lf 128108474425509) (lf 128108474425509)) (node (lf 8658034753) (lf 1153052355081388112) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 125905424130181) (lf 95669055520814) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 1135032463845720164) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 8707709964190497603610) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 9150539907251877609496) (lf 7449485359) (lf 7449485359)) (node (lf 14967087323) (lf 990890335318802468) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 8707908125872637149216) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421711769747) (lf 878304193193394216) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 6510338129) (lf 693629114774667272) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653501) (lf 15570108496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104918) (lf 139651400097918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 116561655726164) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 8781370831999322030092) (lf 128108608643271) (lf 128108608643271)) (lf 1157564758855778496))) (node (node (node (lf 1188963496369373188) (lf 3244363) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745435815) (lf 864790094165835828) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 12013600776) (lf 6375989319) (lf 6375989319)) (node (lf 8657952877) (lf 1062934181703188506) (lf 8657952877) (lf 8657952877))) (node (node (lf 14295474323) (lf 13087637648) (lf 14295474323) (lf 14295474323)) (node (lf 1466515) (lf 8412471988117571960860) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 974928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 130852890460196) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521677) (lf 116561320181844) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 954857690277511208) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 1071931485487235080) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 130857722298476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357631633) (lf 1135030264486920288) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 1117015864433901664) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032807) (lf 120955675049996) (lf 8121032807) (lf 8121032807)) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3293533) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 116561655496788) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16443482325) (lf 16577036300) (lf 16443482325) (lf 16443482325)) (node (lf 7047094321) (lf 990879885126139936) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 9150368772665060474908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 17181335680) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 17180917808) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832378013) (lf 109964250480692) (lf 14832378013) (lf 14832378013)) (node (lf 11658630518499585720348) (lf 900825489865179176) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15772475619) (lf 8707754990291166740488) (lf 15772475619) (lf 15772475619)) (node (lf 8658083965) (lf 8707908146763358076998) (lf 8658083965) (lf 8658083965))) (node (node (lf 123705863905425) (lf 109961364504600) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027620231151776) (lf 8265006135112823734324) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835670185) (lf 8560280119092047478796) (lf 136904835670185) (lf 136904835670185)) (lf 3293473))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 8265006124671624773784) (lf 783712106733486108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 900825491073138746) (lf 1630403) (lf 1630403)) (node (lf 1117020816129196200) (lf 9445732841830971326476) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7379454317793767399558) (lf 3277151) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 138551888052348) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376054855) (lf 1112511163147206668) (lf 6376054855) (lf 6376054855)) (node (lf 1007715) (lf 103364830920736) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 1026927927625547800) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 9297969746852769595420) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 1112516664597741638) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 120952453726256) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 1116999922052169780) (lf 14832345229) (lf 14832345229)) (node (lf 103916399665325) (lf 1035937876733116456) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139264549) (lf 1071931485487497224) (lf 57731139264549) (lf 57731139264549)) (node (lf 70927023808577) (lf 1044956066809086032) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1008893187614048286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15570903238) (lf 9372062987713613070400) (lf 15570903238) (lf 15570903238)) (node (lf 1639378441399517284) (lf 738675006653104154) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828892453732493) (lf 3391859) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885273) (lf 16577200160) (lf 8120885273) (lf 8120885273)) (node (lf 9224480056518695862450) (lf 990879885126402080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 1135017067730141212) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 1062970466325332060) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 8560280145480326545468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326807) (lf 1035935129564659776) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 1135006073687605300) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 8781343810401557757964) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002305) (lf 9445804943405474496604) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1122439) (lf 3408193) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 116559776448596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 9150593984532266614870) (lf 1794243) (lf 1794243)) (node (lf 8523735143) (lf 122056126218266) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570256915) (lf 3359103) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 7084261378811794538524) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846151899) (lf 1466416) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 90165322580004) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 1026927928699289640) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 963864888861179934) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329633) (lf 720650712538939400) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104127525053) (lf 127558113624156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 35736342749209) (lf 1117009268907638868) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 136352865026168) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 990868890009862156) (lf 131407143526599) (lf 131407143526599)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3211601) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 954865385248292922) (lf 11745419399) (lf 11745419399)) (node (lf 1728595) (lf 999897532694511624) (lf 1728595) (lf 1728595)) (node (lf 8657952849) (lf 8707854079378573721626) (lf 8657952849) (lf 8657952849))) (node (node (lf 12147957893) (lf 13423370384) (lf 12147957893) (lf 12147957893)) (node (lf 103916265447589) (lf 810742501396086812) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766813) (lf 16577708126) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283625) (lf 8707854084876131860516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521223397517) (lf 136352529481848) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 7084360464600666636328) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 108860778528776) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358887615) (lf 1044943972181082182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863954585) (lf 1144039662764933220) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241712) (lf 6862999539014284247086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 140746884644876) (lf 66527500738601) (lf 66527500738601)) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3424553) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 109961632940060) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 963880283903017018) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 893035) (lf 9445795892225754628108) (lf 893035) (lf 893035))) (node (node (lf 17985282052) (lf 3375461) (lf 17985282052) (lf 17985282052)) (node (lf 128104447385737) (lf 1144030863249358932) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211661586583) (lf 1112519959240359948) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8781496943784004911136) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 8264979100320919928860) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 1153030368271532102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 1071977664975962160) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 109964250529850) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 9150611973642008690728) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328477483045) (lf 8560289124092278980616) (lf 64328477483045) (lf 64328477483045)) (node (lf 8658067577) (lf 1044957166320730192) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 94569275457576) (lf 99517413499043) (lf 99517413499043)) (node (lf 127556839325832) (lf 1135023667752697940) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 84667764441114) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745353873) (lf 3375481) (lf 11745353873) (lf 11745353873)) (node (lf 103365704188044) (lf 1116987275789402136) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120967193) (lf 1112511164489383968) (lf 8120967193) (lf 8120967193)) (node (lf 8121131093) (lf 1071944679627030560) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 1008913529518686238) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621446814) (lf 630578717843881992) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180253) (lf 122059079008326) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10671579287) (lf 116561655914580) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808193998979228) (lf 1008908582655885370) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099005867797004452) (lf 87970325725196) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224751841))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 126455381098598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906611405) (lf 9298276032309361573990) (lf 15906611405) (lf 15906611405)) (node (lf 131407411994799) (lf 140747824168986) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 9371657643955939688476) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9224371956933029675162) (lf 16577429564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 103365099356196) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 1144021519011135528) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 9150539910550412492830) (lf 4228341787) (lf 4228341787)) (node (lf 70925010313297) (lf 738665111048454152) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513899808129212) (lf 127558247841886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293657) (lf 1035945575126450262) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 1026937274816561236) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 103363488743436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211529))) (node (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 1144016569598197818) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 1112473779751305228) (lf 14430134419) (lf 14430134419)) (node (lf 7315726417) (lf 8707908122574102265882) (lf 7315726417) (lf 7315726417))) (node (node (lf 810733705035399300) (lf 125357412974692) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12685058213) (lf 954857689472204828) (lf 12685058213) (lf 12685058213)) (node (lf 139103322218653) (lf 16577790056) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 13288128560) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861595) (lf 109964250431534) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 9297969753449839362088) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859683) (lf 127552476479496) (lf 1859683) (lf 1859683)) (node (lf 140203773386943) (lf 8191345269503022563398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223381137) (lf 1135043458626453624) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744801) (lf 9297996778346138517550) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659625) (lf 8781541968785162420236) (lf 128108608659625) (lf 128108608659625)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1026906486611935260) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 9298167921729048674362) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 7305631313796454940698) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 1144037460319125600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108003719927611542) (lf 12013748250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 122056528871456) (lf 2023651) (lf 2023651))) (node (node (lf 2214797321) (lf 878307490923020316) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 8265006121918684200988) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 135805524607056) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52231030431771) (lf 1116999922454822970) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557073053) (lf 9298275998224501112872) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134568226422340206628) (lf 6936669403027247153164) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 8658067521) (lf 1153049056546455632) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 109962438246440) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 1135030264822464608) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 103364428267546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11678236816) (lf 3473785) (lf 11678236816) (lf 11678236816)) (node (lf 1062952877763625100) (lf 1117002668952191000) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376104027) (lf 16577232932) (lf 6376104027) (lf 6376104027)) (node (lf 8389566517) (lf 8707854082677108604960) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426501156891) (lf 94569274826792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 9445363544462503018504) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 140750776959046) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 126457260564582) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1116998272247857216) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8191075021639542636556) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410592))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 837765197866680366) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 806232303356608520) (lf 5436465223) (lf 5436465223)) (node (lf 131407344877742) (lf 990876586591518746) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147957907) (lf 107212853870620) (lf 12147957907) (lf 12147957907)) (node (lf 1482931) (lf 900812294920142876) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 16577511494) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 122056797306916) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069837) (lf 105564659540032) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528627387) (lf 837764099965665320) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510223393) (lf 999873890375565320) (lf 6510223393) (lf 6510223393)) (node (lf 70927023726687) (lf 129757942218856) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225560) (lf 1026943873429831776) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 1144030865128407124) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 8781496932788888633356) (lf 7047274597) (lf 7047274597)) (lf 3326217))) (node (node (node (lf 92919001391241) (lf 3195229) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 1116998270368809024) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241820755) (lf 9395658764) (lf 6241820755) (lf 6241820755)) (node (lf 7315529777) (lf 90170691190816) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087519223940) (lf 139651064135806) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 9002857885867424759972) (lf 1116987276057837596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053652125) (lf 16577822828) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056315) (lf 15570108464) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 1144021519413788718) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 8412553059507934543912) (lf 68723839311925) (lf 68723839311925)) (node (lf 106993846205060452603936802) (lf 891787498379329544) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9408965512754617893054) (lf 8560289158177139441734) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863938193) (lf 756688309945958424) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 7084387492795500675124) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 1071933684510752780) (lf 136904835899593) (lf 136904835899593)) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1144000076923781148) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 9150593972437638709312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16846282987) (lf 8707583863400931000346) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 163831125229602) (lf 6198808653873847435288) (lf 163831125229602) (lf 163831125229602)) (node (lf 8120885333) (lf 1071955127940530202) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 140748226822176) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 10268893321) (lf 10268893321)) (node (lf 4362543157) (lf 1008916278163537948) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 140754065293392) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329235005) (lf 130854501072956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805829787) (lf 954870336271843392) (lf 10805829787) (lf 10805829787)) (node (lf 139100905971885) (lf 837768498280611892) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 8117261023746805940236) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 8560289170271767347292) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 98967590404148) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188972610) (lf 1117019164847833190) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413527748780) (lf 8781496940485470027802) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (node (lf 11142328850567662002214) (lf 8265105198911463276568) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832853203) (lf 1044933530847346724) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 8781695102167609573408) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 878307491728326696) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 8559982879317617229832) (lf 8657838175) (lf 8657838175)) (node (lf 141304224522429) (lf 15838576720) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 963886881576763476) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 117661167353942) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643239) (lf 738667307924226060) (lf 128108608643239) (lf 128108608643239)) (lf 1157563659344150720))) (node (node (node (lf 1188972292462395396) (lf 3260747) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11342766215) (lf 109963243552820) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 16577003528) (lf 7449731143) (lf 7449731143)) (node (lf 7449976913) (lf 1071941381092147226) (lf 7449976913) (lf 7449976913))) (node (node (lf 14295670931) (lf 107214061830190) (lf 14295670931) (lf 14295670931)) (node (lf 1482805) (lf 8486258964412544385052) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 2023504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 140748495257636) (lf 2023655) (lf 2023655))) (node (node (lf 51131384602653) (lf 123156845822019) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 8264925063722461151272) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212065) (lf 103363220307976) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711701987074490430) (lf 140753327095916) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 106113677910173) (lf 1144037463741677664) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 1135030262943416416) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047274537) (lf 122055186694156) (lf 7047274537) (lf 7047274537)) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3342685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 123158725263456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 134155184283858) (lf 891811141905858572) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657707057) (lf 999887084515098656) (lf 8657707057) (lf 8657707057))) (node (node (lf 10268893331) (lf 109964250251288) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 6862999529118679597084) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 17181892736) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833403) (lf 108857020432432) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638221) (lf 963877534721294388) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696767516) (lf 9298023796645367906344) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15504007331) (lf 9445624753240890982408) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 9445777909713082318918) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123708011454617) (lf 1008889889079164952) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119008) (lf 8412580087702768582708) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425608) (lf 8781641047976964751372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p35693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114425e9130a27b0d1418d513b808e02ec05a50f9a18a02f487c507d897a41f289cc0bb1ff144de42187fea15f1fdc45d87e7215d44d6899844ca0bb1b8482e51338c3e18743535131830e13fa897c1ab0e7144b67b487211ec544ae1ee81d4a25343841a688190fd204da893d0a706361bac3df512586660fe2891d0d707fa448615a8a42a23f0934175831aa23b0ad4575511b9ef63dac2308f649ef7116c22c8f7aa233009c2265117822603c239cc5610e7144563b7852ca2271d9432c51118f7614b43de8705221f1afc3a8510d8e0e0d7a885c40b0d4d43f62a684dea0ff059c87e80a2902741fc4095109867a0fe2883c34d21c244161bf9103902622e441f510186760fea870c43721c143fe093831aa1fb110c0a250fb8246020287cc0a700760ac2751c2bb0541385e75081511ca136c605d8d769b373a8c0da8d9b1c2e05546d84ea3829a3a8c6d890cb1b353a8e0a6815b02c2055475190d11c2d43de1a6837ea1eb210c3f150f3824603c2878c11301dd43be1f281d4a1d31d9425e8451030e157427d90e90a5143b644f87fa9b37056c0a88d9aa1d722ec43b50e988f6125a873c52f098a43963708496a1c702f48628017016543861a682a2a1bf12f429650dd816e436e05c80470185435e25e876521ad436625e90d78aba14b286ac047017602ca869c15f09bd43460658752a19f011c05f80b2a19b056c04850cb819613240a250c989de431e5dc809914f1431622880bd0302028a861c02d011d430637086dd0a6142fe22190bd8dc21b7429450bb83760f4c05c50b98b82195a85bc28b010942d604687d90fb622e445d87e50f9e04d4004805ea1671ba435350b1805a017a80dd01b01e11fa644f87e8a15f0d3409b50ad8a9242ae2ab8e948e731d94296472d8e5a1ce435350a9888a170432a50a787de0fdc18d50a58882428e16e82db0055428613a8222a13f15242ab8eb2a13b04a4040509b8aaa3d32411c889104542663b287b6a12f06ac295509590de21fc232843509b914fe29f90950a7a15247d050958a7e3e3429a8f928a7f14fc2aa854b1f09424e00c909188a602a2847c291024e0212846c1a503520c6a845c2571f5d42261a0812aa10f042424a50258dba0f3c81247738dba1dca842c3430531420e37c86d70efa192c3ad435d85b20d72840c211100941fe45c87cca0fb157c27f486390c610fa83dc08f08ca41e63f1884310dd0d761e6835ca0ef0f241fd46f18db61bc2561c6db158541d604790738fba017c838c8ad0fa11bd636d86f4a08f411c4634fcd8db63f32423c84705c541be1a28fcc86a70b4c0978352a0db0b4c1a9506b9192231a834c24d0565419e18883fea0cb07e41fe506383ea0ff2830cfc10fb12b0e2fe8ac2a0bf043482ec469092d416e44088b910c9212e425884d118920a645a8828906f232441b50598ae2164a82bc3892029415636580f6a0a709842e850518b361a9a827d03b05c5413633f86750cd23e62810c6db2041412e34e874ca0930f4c32b482d81d613ea3e4c7c910590b8e16882e2a08f2324457481191462042822c849116722d445950438d8e1d32820c7010e9540fe40888a3116d40f6157862f049940ee41388b0a073074c81bc7db206b22ec3fb50338d961d32818c6cb0e021d32817c7c9109540b67328dfd029e3ad2815c5790b5140a636d86c1204e0c0c37748a58db61b1419c86ee8f971f2c4528688a04f15e42e84847908e209e4608826a04b1c2c3b9482f8f9620bc17e50239092203e45a880e9133232444c50218d7e1bba450c8a31141407e34f831aa03b1c04353501b872603d27dec2d91f79406616c86dd0e161a9a17bc2d705ed3ef63858fbc90172264464880a955f1c043b84aab955e12a45555017842e09b23a9c4c302891d3e3a9868d0e9d405616c870706c5404e370810508d21252808c6db0d822af2807c2d906b9403636d900c957f1b243a845b38db62afa2d6c6df04ca15fc2e744018b5a1a3c2d943fd88020c041fe500d86861b0c379500b81960512804c6cd0b51401e3d683c90ee540161a08298a00705e4800c03901453ffe19e81e502553ff61558453007602927fdc30f07f53fe62288039030e028a7fbc33f0de9107e203841e9feb1b6c561c3430de92b0619d83410415207e346869d08fd0afe36b83bf0ebe0afc46788a3103d0a6e1a0810502550a5e14b830305352af61a186f295772aec55e8ac1093a2b0a7f9c3450de92afe1a286f295772ae455f849f15752ae625184a915713fc636086ec9fdf043429383d5092a1a743b94fed816602d40418081021a0f441a08fbe9fd722e440947c78f8e215a7f4c09109be3f9e3ef8fe5913e21ea7f1c26504c6195a7f0c02f04f2017a3e2c7c510353f7e30b844c9fbb048c0774fdb9112201a7ecc4c50d4d3f5e45d88149fab13242264805806220140474fd384ea3f46022805e9f9f184415e82a09f9b1afc3784fcb86820a527e4c33d07fd3f1e46088a6909f22e44274fc5902622e43ec4fc382420c6a7e0c8b90fc9201611287dd01c322b440240d581aa03840154fbf8dbe098418d4fbd879e0d9211ec22d047a00aa7ddc33d03f604aa7dcc6dd0ca63ede13485d29727175c2f28b929f6b09842e745958bae15c42ca4fb3820a12527d8c31f06d20f9a7d7c5710b713eb611482370055) (ReplayFast.packedGroup 6 0xad457282c915a201ec57643c1a2ee14cc6d884571c261d9422f87790fa2141486e82c3056a0f0446383dd01f62be43d98aea918f10d47538fe91b650f0615a87790a0a3ab41ee80fb158a2bec57586d707821d7c3da83f9118e2bdc18e833b11921aac56888af0bd21b92756cead0e423a9a8bbce130eca1f448ab9177037202bc32c865b0896187c36f919d0a5146e68dc815902be38628dccea702a2395a8bbc7d11c26455c3b2852d0a5e112c26284c70dc236d43a886bf0f7a0fe41828496833745dc0cd8ea6a36f009407a51b586760fe28cac52d2196132426382b5031a1d4455f8af115de1afc8bac4a915ed384e7098db0a2df361c8a5c4350a9a45c281ac1d91d1340d443b4e618c12181c2bc85d290af10dc219889d10ae39825bdc2c916f536c63e884351ba61d947448ea1225a3d8c1ee815f229636c4883916f0a5a14cc8b8c4df10ee045c45d87f703b145be0c781b51ed5441e22584c90cb2441c728514b9d42057c21a8de9012243f63f1884310fe43f2744c6771e651f463e88f691732115c79f4b999d123da23e8c4bd0fa202fc05e912f1ba6115c22f8d871bee00b404787db11761f3c7e882c917313986313858522ea18025ccc45f097a44bc22b8d190abe06ac29687630ed22e640b5835f028d2e6625e912f08ae117c05f8d87017a37dc016808f0fc2222440d90e11cbd1f4625e8b991ed2115c5dd87d1029a05448a581b51cc1452e8b88675201639723e8c7d117323da422b80bb17760f741fe818708522c52730ce5d0cea398289fd13f0cea465289fce61168a20fa874c7951f3541368268f9c97331f4425e855d21d21f446e9845708be3abc5cc814d02a2397c0da916e9733115c22f8eaf07ba44fc3898b991cc7063c0da917d1cbd366e23d86a697331cdc86c87a71732061c5754b99897a15742958451012e026427d846922951f466cd845717322eec3e8815b1beb37d433a8df88fa3366c22b8b9917760f741fe87d10a66398c33a8df501221f843ed88891176206c3fb912b031e437415d82b515d643840b88e5c9cc70f741fe8df901221f843ed88891176206c3fb912b031e437415d82b515d643840b88e6097773ab433a8eb08fa32e641fe8e631b36115c8da8ead1f360f743e887890f2a1e6c15a8bb917762edc3b586bf0e951f461ee87d0a36b2e646cd8e898cea115c7a14b999cc6366c25e855d0eca435c8ab8e890a52063c0da80af0e261cac1b082b51f062e628cad17d1cb93e0e3708445029a465427d4b9988ae030c5cc83dd1f0643348be8d9c9f07111422b87e10fb21f6c44488b9117621043f287f70702074416f81131f06390a8d9c037051e09427c1c6e1086a04d40628035232a03d25ccce19069a20fc1658b989b37398c6cd8f69056a15747b490d7036a063c8ab87130e560d847b5867708c63e0672a834d175d3dae7508e5107ba45f27b4cf6b1ed219fc7c14f6b8cea19dc7b64e898eca435c05786589cc7374c709c45708be3d026e9cdd31ed2116c7c04dd38cc219dc7b54dad899206d47314d979c2636b46cb81531ba5384e709814f02ba38e2709ce8902ae384a8d8c27b00c546be3e791ad91761f6a8d5c239052d46a6204844ca2ff00b48bf47f39e2e1c5c79041998ebe1fcc0cc4e63828a37ee00f80b29b43398c6fd81591b41398e0aa81611cc5469e0cf90d0a20f0aec88351a58e121dca85ac02d2169468e29683d3058946860238e1b806a01fa6dac767058619621b0c2d9079a0d826cfc11700b9364e6c9815b02a2057c6cf4d939b6a05840ac8d929b6b36d40aa8e1aa33f24e44ac82c712a146763a88691092d466e04c88e4a333154c26f511d831a44728cbc2d906c14656234847d092e0c348c9c6a72266102c2265191800a0a828c7c1ab21cd45d62da84149a2f45d47c4871b1a2d46361a68e5ca2eb1c643908f8d21cf02cc02785610eca439c8974d178166013c68b8f9b0ac21d94897852f098a125a865c14d22ea37cc0ac90cb1b3945d60a6815502c245d2104c209040a0cf41fd518b85d6091a8c4c4690d4d461e150800500b946168c08291067a01fa8c1c28b024e01fa8c0c6eb0f7145fe13d8fd0914f229c344517d869a20fe21a883ea18f431c58d516da2da04e28bdc03902da032c07b5179869a34f28bbc14d02a2057c8bad0cb1cad2d161a68e6091a30d3472b47598042091a0cdc14d02b2432c70c40fb831a04b426480cb218214c40a582d906be1a7437b849701f60c141fc8b4517760f0436b875903361fce468888b0fe545ce06980cf092d45c68688e60a2df434472f516d801e0a928b5c1511b3945a615d818f21b920fe1bf81371f8220fa898c4510e2644c287bc15121ed43a63b290d70a5206e437090e8a2cf117c22b8eaf219a37da8abc76522ad459644f87d2a2c7045c0315161829e457e0c9915d8a82045c0e9515ba1d6219a8acc1b52195455e3dd87b7067e0fe40dd82c30a5a112c32c47d1856a2ed2032c8ad0fa2018e032800100c545567dd833d22a70c441fc4fff82023ffa8a8c7df21da076282fc6e120bd452e860852b092e04248a5514f8f761edc19f83f8a29b1b840868496a2974304295852d092e1d8c186810f0d4e102c22685810055452612e82c4a28f007c0a5914585b20d7a8a1c45121f3060487c51418fca22e43fa513f8aba)) (q (ReplayFast.packedGroup 6 0x6ac07d8f6908ae066405b845f209a0b0c0598023097a450c2af852d056a0824328844d09ee294c0cc809f01f63da422b9143056a157c5cc90e9149503ee0cc809f035602cc0278051016e03ec0cd90e70ac2374c22f8d191f32346c85386711f2a44442b090a704161da43b1831b224e2b041a287510d1e1b1c7db8600833715840d580b3009e014401f90cf097a435c87190d90a5643046e987690902117c6c38d191f3237dc016831b214e19c40478ac104163e543f18345224e210c389885681f7027c0cc8457231e374a04fc19901f63da422b8bbb013e056c0af8df51ff20f0204fc0fb1ed2115c22f904d17760f741fe8199013e066c0e88bbb07ba0ff41af81b51b5a05d4891435f87ba12f45218a0d056a4324296818f227d066e22b845f209a2eec1ee83fd033607463a78a7883372eec1ee819b031e06d489f409f81f63da422b845f209a2eec1fe81990f8e0f0425e81d1013e06d405b80b30a624304161804f092e1a748a3409f88ae117c82687c7078212f41ee8a4311ca283453d82b5013e11343be861f1a3a2d141b18a6283a3115c3e383c1097a117c8268bbb07ba0ff40cd851f226244820cdc4bd016e02cc3288023089a114489140fb8332066c0e880fb029a36b48dc40fb83a2066c21a80fb031e06d41af853308660f743f28e890ffd1f961ee8435102a0d3409b87e511721fd40ea48159cae1c8472e44339d5a10ca1afc19b03a20d7c07d818f036a455c389843307ba1ffc0dd8199102a153453983f9067a0cec8d04815833207441af80fb031e06ec0da91570e26066c21983dd0ffe403c2a6914b22f229a23ffce5711a220fa219c4351fd23864165912881f703ec1af876503a2066c0cc88150a6643543ff83dd103610cc656481ba25a3d8c8a58d768fff43547508ead0ffd20560598017003e02dc161876522ae14b4263881b157e0fe419e833301e903ee0cd8199056a03ec0da8463831a281207dc35f0eca19040cd87790332118c1ee80fa88c706641af8765056a07440cd8ead14a6231c299919486bf07440cd8dd308be3e2c7578f9902be0f74390835f1cc6118a403c87711761fdc0ea47fb85220c6a231cf8b1f321c8475783dd02be43548b7435f88be3e647c587211d5e057c21a90fd22cd07460cd8779033210d422d84570cee118c33e8dd31ee63a947be876502be0f7407d81d1031e06d489590af1ca907460af8d091a1610dc05b80b321aa0aec16082c3009e35f418d914b022e1bac38981d90f721fdc19e8333117627ec40a8371054503ee28282b5140a06340da80b7058603ea0cdc199097a15740cd81d10eca435c8ab8529036a1cac1af814d1f061fec22880a3003a11323fdc7fb02b645aa3fdcdb302aa38621afc19b03a2435c2ae9157036a06640dd8ff906bd0e063e287ea86bf403c15a835f140a290c52584f507f20cf452384ab13f10d7e1ee8a41069a38620e8c35f08be066c0cc8eaf1f3207440a681511b5a397a0e8c45f1d5e0f741c0818f036a397c8be845f070206d472f818f0ce23e543128ff908be3abc1ee843522ce1f843ec87db111222e445d88070fca1fdc09b813503a20dc400780030226089c77281171b0e0a3c8d047d185fa213441a43818aba12f405b80b300a2468a1afc19b0aba374c86b9157031e06d43898e171ed5066e2ae819908ae19dc2318dd321ae06ec0da900f1caa0d3453441998fa2066c0d580bd017e06643a78f6908ae0f0486587c706be0ad457c81f517710d7e22b87c7086a0b341ef8df91b12024401680450fc61f6c42188bb10fe1f3c26f84e10956016a0ccc19b017e02f40d581bf0fa214143bc856106be432c3fd845f07021d9439c844b0992131c15a8db5201e206c0fa81fb158a2bec5508ae901fa0eec36b819890371eec88787bc8703117c21b8f8b1f3237dc6c38721012200b43f087db111222ec44d881b10821f3c31385851fa209bc16482cd04ea0e0477282df086e0ad4150820f04911fee0d590cb1ba637a489687650e72024426491070fc239441658889103643821afc19b0ac202f40d584570cee118c6e987390896132415a8db5201e3e020cdc7d103363da422b845f177641341ee83c10f8e057c1fe874f17720d7c04c8b1a8f8f1c6c3908f9a87833e2433a8f8c86bf0ff4061835f036a44721afc04707fa437416182b515d625640c684c9006a032c015814b05b60d7c3b5856d0a59066e3e88db108ae0f048dc81b503350f06709876522ee14cc6d884570fa210d41e080bb1b0a1f1c3ff818f036a3fa43fd8e8983aa3a2426f4fe9a2fa38623ffc7c708ae32b43ff4d858eca115c21a8ead08660f743fd818f036a1c840ea90af1cb91f9e45d87e6995b115c21a87fb09be21f4444884106fe452c1a491791193132443dc0cb02951fee22b8d811fd2045c16481d900c645943fd47ff886a32b475384df10fa2224420837f06920d3470c84c9029645cc29847c788ae10dc21a82cd05960f747538d4709be011443e887b1112227c40d87d32322017a219c4571d5a0f7421982bb119110ce22b84330172196432d803f089616d429884810ffe1c843e38d848fff36043e3c11703b210543e387fe9193115c21b8fe90e4223246c24fe988ae10dc6c088c9808a045c0ec87f70ff622ec44f88150fa6461a1e0c7d101860f040da80af031a) (ReplayFast.packedGroup 6 0xa2c1428fad23d7032418d51e98012367a8f3d1450e1a1132837d06f0a21465e3839196a3cb044c07a51e3805e37da8f0c4870a21472630788630fda20748e451df8056036c127505388be414a8eec1b90165476e84b8638a393472409a51d990a6216a8b9c7cb22e5366e23e8d9aa3af14ec0ea51d584820bda8e9c60f10b147463b28654a39f43541e8913aa39b06ec86a51cb8c1e0a82883c149220e051244fc04d083e227c20e51c9801e0a828e3c3250da9471618a82c4a3870f340a451c190be14428dfc1b521a946f64408724a37709942bf821ca35f0b7c11151a98636049c8d051a7821a12623fdc2890ff5468e2308830a33b053c25d81930a22220c44287e710a604d40048410a32b11cc353519185820b0c18d518f88f6425a8c6c1b903760c6a8c3c46f21c93df629d8f7ca2fb05c48bcc0cb029137de27b804508ba121c6fb5177889a05243869144a2e722f4392516f8226074a17ec88d05f945ae119802aa22f031488b51678326459625d8134a2af1844150514b809e014418d4209836608228a3c0cb221a402a405c2571016224a8a1c3cf0a6144fe093881aa2630084126512d9f8a0242894c4071fbd448e08f831aa243015c18d511d96b617a45e3511b879a4512888c44f0e8211f4280510f8c2e3f52886c5010292441e1e6884c9fa309e47e850fd866e04aa87ac03901510d3e1a783510f8d43a62298e54a1cf114c155803b01513f0e3628fc29e4b00dc79250e181de1b4407843618e0e0d82865c1ab219d432605f8433211a433a857c56309fd425e30d86190d4d423e2438410a11718448619087a1ea218a841c1d10d4e186c226504d8c2e168c826506f90b2220a829c61110b1414630b90b89f870ce437840f984ea3f0c3f240f381f20064079504d8b3a3fba814c275204f430c8d790b0a023002c4025007833e02e27fbc4751c353fce26586a69fe346bc0474fef889e18d47f6c7410e5e07448d486a69b63067c6d84fe9879621327e3d17f1f8746bc8614fb7831e43525c0c48717013ed639a86a69f67113c39d86349f6300c410880931f5f3f147e74f9b8f7e1ef438087769f3302d40ee80b89f2b16848284f918f461d327c5c0b3009e0c6a7c4c46909293e0e30b86389f0312e409c4f7d896e13727bdc1291f85386e25b8e1a9ef343d40464f738fb202327b5c6c90e993da63b290a89e4b0a3c03f4dd38e721d946e94eaf8f8a0a82756c7650a513a9605e8ff89d130c6c731c107021600aa72fc2110541397606090029cab02f48014e1b8a6a137270cc04d0055385e22587389c2716141124df78f9a213c2084de99bd20a826fac81b00fd37a640e88629ba7112c32a459d843216726d9c5e500bd36c60b2900a9b0b085c0154d7d897204da41ec83d11a5347626487389a371d943dd4ab99f8212e409c801110612306016808c917f048c70d48bb8c1e20c245cc11d024a0c6a2cec59d0b76160a45ac84b0e4d22b602980b8879f1c2c1e791449157009407748a98abe437a453c5c1083d228e02980b2913f011c7f64895806a423a449c6d921151d762578ab88dcb1b647d745b98db216e236ac6d50dc91b5e36b875c8ebf1b5c3af475b8dae1d6a207c403081d105620184148827100c20942e185a20b82172c2d105c91046201841091230ecc7d8488b82ca469a426c2d9221906660cc84571ef520f6426883c8fe321343f8485d916a2172421c8b511252076421881c9013210c40447ed90861fb242cc8bb10b1200e45d88028fdf222c3f7488d91462252444c8c1114d220646088be90e723044484839918220e22bbc8890aed2106444884090e3227c4394015915a0052430c8ad10e1214e4568852906322e441847c191721f0242fc8b911011a26455868890bb22a43444577911a15da21fc85f087d216e42e843e90b3216c21f483390c210fa418c859087d0bf641982fc8f8720c417e40158f8600523e0c7c10029346636d906e9a2f0efc8414d0b8dbe414a684c46f210d2abe36e8aae995b17ac8144bbb8dbe409a5ccc6dd200d2d1636e8fee95831b6c7f94abf8db63fc255ec6db1fed27ee36d8abc8847101c211436585b20d921b1c2d906c51dde36e87768ee31b743b84473881211ca379c6db0de51bbe36d86ee8ddb1b6c37647758dba1dd22e8c6df0ba1234636f8fb68ba71b7c2e945cd8dbe1732463c6df1f69173e36f85ce8843101c210441d880e10722c1c40b0b05087616d821c91371b847d944938dc2124a24dc6e109351256370849489331b8424c48878bf2404243bc89f110d074626081d090af12f42af9096906b05f4091820c9037012440d41818182060240dc04b06351f6e43388bb0fb60242405c80b04f906062288181102b00cc05147d789420172044c8430fad021e043801701111ffe39084de8fcb011485847e3822e15340ec44f7808a367a04fc09f09ee3c523e3c2fd0d123f1c41844f788ae19dc7924497886a44a2128c28d06350926128801b049110ce02882c101690f06363875086bf0cf40774209835e0c6a0e8c4bf0d4d03ee0078138813f027c07d81d108ba3cea0e8c0fb1e55066e2a0912a8333446c22e845f1f2103ee22b84590cee3de204fc199013e06ac07d8f6908ae117c826819b0e9e345c05b82c30166005c00f8a53056a41fc8078a6d168a19d48c6419b813e))) (q (q (ReplayFast.packedGroup 6 0xccc9aec6cb05ed4d6e3d8833f1f994d668359246a6af0f2c1b25355879619629a9cfc31fea093207dcfeb1f820a8c14f843d01f54d460c4856ca69f157c103534d8dfe1b5a9a5c6c52695408e193902304f94d2e19c86f2a6930ce436282f6a68f0e7c2805345806241ea9a1d07100b54d063a3863aa67f101c20492aca67b23b4015533b8f463f3283bc33f0f5641da83fc19f1bf641fa99cc3d10102020c085812704ba0c6a99bc6c30b654cd63b481ad0a594cce25c834d25fe0e04929533186820c6a997c39707f9478625b91e0a65b0574048532b806e0b9c1458246a653062c988532782c20242992c2111f9d1d163a286a6a64719ac7ae5321898a14a298fc2e30d7a1adc270531d80a600aa98dc4ff09f611343a2873308f6442a98cc16d20014c4601d9310a62f00ec15380a4a41b12e41a692ff001e483298ac1b3019645da878c0c521e14c4e1ee815f0fc54c4615380a8a4a71844929530f86820a4a986c86920e2458a985d1ad0fce02340019166a16f00dc85b5309843a00aa983c04d01052ae61a6861115714c1608981d8a60711240155301a1c211fc0784fd1804216b420f47eb805e3f4221dc04d083d10e621c801108764bfc1a687eb0f8a0a9297fc34d02b204e297ec45102ea20520cec0cf033a051297dc17f01414be60af912aa5ef0bbc12352f582de4562979c17b07ea0eba978c285042e091a977c0c9023e03d2976cfe701214bae2d3859f0d4d4ba60fb81e111454b9e05c81eb01694b9622d84591ea521ce2218872a5c70c9417252e185a60eec3e852df80a6171c20f5119899a0d6488c52dd8b4e167c0e852db8c2e113c91e91a508994b662d192d788a61fa61558f82887f183c1a6843f10661fa43e292d58272003c93240a788a60ab405352d382be14ec25b87fea5a3056c049520d9f823fac09b829f031e48322aac55508c94b3e0228412a59b09d402f420b8166082c0278051214d4b2e23492c9821a1252963c5a30c6d3de626f8f7910fd4b1613d90b0a58702f4960c1ab11454afe08b89f8a0c3418404652738e7a18da902c4bd0aba4812890d2730121015602a9120a57b040429552bb804a006c07a51b7807a46dc12752b997ba12b45e652b781320ad295ad14502914ace876886b90d61192958c40708990226232808900c54abe029841ca55b041487252ab86220c040955119a2320522954ca1b1422127c5095219a4320172953c01722614a9650d84a91429446e0a4911b02894a8e2ab8464a54300f407a929f804a093294ec54508c9019603287dc988b062407947758a3e0f543ba4ba181d203640154b9f892a1d72573cb9f17422b9c1b48aea97432e7c1b5836f17412e266228b890bba2e1a5e1cbc30bc62f1a94dc4590a7a11925d4c5c100a612542114b9f95d22e7c1ba8ba89773060c1d54ba7a5362ee45d3836917614a6e94d8ba906e22e8294dc36d06ee2e7a07fc10301fe00aa94cc02f19694a5e0c192958e7e13f2949c58d1bc14a463f4886aa51f09c43e3528d8b360742945c10900554a2622585bb0cad4a1e2e38422986719c433e8f3e9863292c52484a314a12ade37c92470e4e22044654ab3956630c455a84a3156d30c625384a518692ace6188ab3095e30ca942c58d170930461bd836f18214a0e2259281888618d28e3c6b1238d49fe3e488c4988f20dc45e4c458bd2177c61f4c438dbe1b7432a4c41807a03ba55dc5f10de51d7655d875d188212942508c449883310c2558c468ebb12b43ae84a7188147ae01e80f301e20b5c8f5527d9036021293dd27b0bca17a461d527b9712178c5c2527990ce227293bc17b07ea081a93ac157097204d2939cfe709b9470625d819323821f62281c4b708b2216227ec4fd0886140a938c3d1058949be2a48464a4db053c048410b821604040404fcb8102020c12e8fcaa4d713240d1852aa4d31174243919ca4cf114c80052658c1e0a92931c0450821498613790b08c7f17f44fd46378c6e111431f525f8a362e6434e889aa4bb00ac85182630635408e81183eaa4b71c0c382844ca4b30efc3ad5257802e00841275255858606a405b5253857a0a8a453c425009a229a928c7bd0f761afc4fd524f8e021e943a4524d8dfe41b2925c1bd03ba492602980b4a48f1be43ad5245876a0fa22f3c5e717122e1c2ec8b848bcf49142f385e11871491661f85db1875490e82d850ea483185c31d523f8e021dca91ec4bd089948ee018808ea4731634402523782ba47ec44e52358c1648ce389863aa46311cc84b51c3a386402a917c4bd0a5521ce2258638901b1654439880ca45b112c27d522b8daa41141f352298072061c05452278972474a912c16d2015488e2ab92191b3d488690f90791139487e016921d82ba0232904c02d2411486e22b855709ee48660448464a42f130c0a4521582ca068c80552138db61802908c1ab0165483e39d856309fe112c31a520d857602da905c18f21ad48260479207a35a481c4338464a40f01143ec87dd109e41c402e84a5082122762a884649013202444e4089811221ba902c73b09f1480e426814aa4031f3c3e68803109e08942eb8412a3ff084411251fd90a621a28fdd079011947e683c808ea3ef12e442c51f5835614b285bc127216d47ce2ae84fea26b101c89a51f18b8a0c6a8f7c6170cb1475636791d4a3db) (ReplayFast.packedGroup 6 0x423aa4cc72d07514f46023842727a1525e1758346a5f70a9c97d54958dc21b742975493857a18441088de88353107c45185c5035206943fd8f7b010d52460d590d6a1670c6c12890b30c01523e1a68ae8a91b0acc1d7548b806e04a49ec5489878a0fea9cad39524c5521e1ef8eb0a7c711a444d80eea28305449f19141287540d629d92d302be40d2a42c6cd08fd520e245841d0bda108aa40c025188151fe306845f1061502615d9409013d50561778185007603cc07b8113004a018c1379414a8fb121c4d8547ba2fa159aa3cc4b723a548360ac920ca8ef1c341b15475832612ec2895473883a108c2e08430a8e3172c211546f82a24f8e1a693e2a8db0aec72f546b869a0544584546984e61b926a5c66b1a95513e01d944ea3e712f48f954678f8a397aa32c76b0e211ba63b285c10caa196c854842308960b04248848b226a0c6c12885a50dd218028bcc16d22f1518e89b81d4a57f0fe419e92be8dcb16543728899111d47960e980c523c950fe093943ea8c3197c742545f88fe03d28e2c311238951761e3839707f140ee1bb903aa8b7219442f8510a8b30b5c16d824ca8af115c22c8f02a89f0a9ca27545585ba0b5c07a5453817600cc2288815014a51460c582b0a89f0614050544d806a047c06480f0a897049c1748c44a8930004208544785160a1418d544588fa1a9aa1ac16f0291460e057942b230650d2a21c4870a215106080831aa87f0bac620543d823e0324088543b832650a2a1cc60f1cbd50de10482d4887f12e40ac843e9f5319ac33e8fa8a86b4e940de5433821a06f28f8c425112a47c420f54318cbe3732258c475096150be1e582c4a85700dc02381b9015e50aa8c1c037008e02bc8c18208a31700dc145918aa85b0094123542ba3060c6aa14c1512255509e0dd9425858622b2a11c349041e49929a3c60f268d37ee0da8dfb02955086684802aa83f0bbc78a53478f8a3f6c8ff82c91cbd202625c941e8c4f183c8ff88090c4d44368bd816d08a2130c91493472219507e0a984dca82f007c22881750ea602ac05145c38412170ca0b541d858606ec05c541ba6f2506643a92d2a82f08240579016a82b0a9c8504251850e0942a09c5c3202d50460a8834d24a60e049f14511832612ec288540f819605b4078540d819605bc620540b8986051a837c4b70a7641ba938c8a324e24922a04c18f1159501e0b69370a75b11449d6540582b6075298ac4c3262945f6261917ca807011c01b90a2a2d709148b5540185ae0b6c12753ff82b60584753487b90f606328eec04f23b94ff625c815709bd4fee203842b11cd4fe6221844b0c754fde36f86e100a6108a794c19f028d39a6794815502c239a2794ce3f02ae3ca29fac46908fd4fce09191a09d7714dc2a78ebaa7e31b7c21153ef884e020a8abc21122ad420e2279082a7db05747be4515831e14529f5c45f24c54fa630b9112a7cf12ec41851a3896e18448d153e5897212dc72c53e38976064c09b53e185ae0b641d653df85ba0b640a44107820e04046204fa18a8a156c7d053dd8b0a18d29edc19f01654f66145807ea7af032c0b7803d05de03da9eac4cd1fe54f4e02393d1817e43ea9e7c1b505a94f36225863ca62b0b540b89314a79710c420f53c9835602da9e3c01d0052091a9e2c2e704914f0e36782f69f1742347c553c18dc2043418d53bf8636085c85053bd8d1a1a6c2d753bb874e04fc1d753b98e7a48fa909c6df242541f62278747030641f29dbc6c70b5d4e9608f91a0821304249d24ab982b22ae28cec45d233948ae166922a87d31e4c1f4536588ae2272907c44f241d0b4601782d0a0770c9481d52ff89724bfa99ac56126694b463c793648873004c21c4577805a4b42202c4050aed18862c08620a737114c9cd52ef806a4bba9b0c32526c14bc601b92f0a0ff02f483f534d877a4d32971c6b125c52aee3618abaa52f158c94b524d877a493268ec1a31a39224e2ed8892a4531144914532988a24ca29afc39526bd4ed63d78d18a767041482e459d8c3a1672684c6e11a114ec61778248a75f18441525341889e4d029d6c4c325614eae261816b09fd4ea63a3939ea74f12dc28846218e1a188282dd05b0a254e96082848f26014e8e36785a8a093412432a52f78af217bc46350d18abe13ea850c03d25ed0b560b890d085a30b5416890a0a743115c967539f898605dc280539d82d20d540d08142a7370ab40525399845a2e829cbc541090e117428850fb806a43ea9cac4810a554e4e2d1824aa7230d143785079a0f24cb29c7c1a90ff54e3606b802a89cb1394226538b88b214dc232538988b24a729c3c03f1b3d4e1625b84dea7071134885c4092215443622881870196130c8869224a7031f2c45e537f855618f29bec6771e294dee0b69158a413115c9045379880612dc22e8830a42b132490a5377a0e221a49375375808a423a9b9c0450fb2213c847486b89ba11647f2886a9fd312dc8d1438d871a3fa281dd3612076471a9b8c0cb0285361620380571b09423e22e908e8ca3194422647278dfa1c9a9b7c6b30dfa18943924d978d760b8a6c9cd931b2d4db619786d4a6d70bbc127536991421a0a915c3270bd21ac43ce922aa6cf1984392463f8d8618fa9b2c6ab0bd21b529b1c6b705c50fa619586ab06da1bf41f4884b0e494d8635882e0a6bf)) (q (ReplayFast.packedGroup 6 0x28fc1108a4d16b216c25aaca3102620bfc1858cc713ee0a4c5aa8b4116b300e49cd4b5584ea28ba5a0c677198528c66668cc713ee04c45a082ff06160a4c16c82d716aa0f74651827514620da45194b55998e27dc0988b4106120bfc1fc830b05260b6416b8a5d14c628d41b7834d04ea3254aae4b4186120bfc1fc830b05261a8c34982d718ae316462d83dd1486559cab48a750c5e16c2098c1310132025c49bc2ff061a0b5c16e955a8f830b6416e814327be02ac22390a282630bfc18589f705260b6c16e8aa508a600e48488cb3005602b40558131198e24dc1648cc706120bfc33582cd198a1f045cd4937998e0c2417f8b550cd60b2c6628b590f8349041cd83f8826327dc6638aa505b60b748488cb3005600fc62e929905fe0c2c149827500be1f3c3e6880316aa2d0416d82dd154a4244659802b05fe0c2c66389f705260b645ab8937007e114c184830d042247fc15e87c10b0a04c47c1816d193d32ce17f830b198e27dc1498c5d127209d40c28ca306120bfc1fc8cb307ba2562ab6c30905fe0b6416b83a5075a1cf41ff49f793ee0aac552556b8596237a4fbc03b05b6331c18582ff05ae093c12382990b4627da552ccc713ef19dc67941c9822e27da0e2c1c50392070458b41c595620714552556985b20b5c53cca5d14c60dc453c5567946a088452e55658066386264ac16d192947f68fe9374aac71c4c26f5561889e44a2aafc02d20f5386616d82dd080e3862aacc1752ab1555e203804d2aad37ee05d9000963713246fd4847863e0da4423889096131a4c352847e82ef2c6c1b88b0880e305dcaac406b80d601c4851555d85b20b5c5058a0906d22832aadc12b01dd556626193deaaaf00d485155559f824bfaaa9c0f1066e03da984c053080e4abc20f8d090b8a4c22a10c5a121053f460298407255e3f44a1055519136108aa1ad0ed22b90046008916686b3032c1ac94348ed31efc3dd86eb0ed20c6a2bec57d0b9d553e2a08f8eaa9b1b3c35347f583a64e9c42f87f49f273e3429d8f928fb705743ed889caa97056caa4d2a301214a362d0928caa8f032c0c65545829e3912a97c02d2a5d550e01682ef007a01143f2805d04de044c455c8ab214155062148aecaa7f06d405c4745889e1d12a9ed207011d1d4e6848752a2b321ec8ac553b84de180aa9cc349119306d44645537819650d2a9ac34d275d466625c81532331476620184b723b24dd2a99c32f04f954c61b88f20aa5f3fc427b529da3f24a72a96c0312a5747e494d55298b0a47faa93d1ad10ce4e22a92c65f1e55548e55c8864aa430554a8fc0310125190e321840eaa3b254c1108962aa1f041424c51578576455a9d7c211275d4a8e8d692a2910b121c0c985110976054444188850fce214ca878134a76f102c22084490c764edc31c551b88b6116470255039baa05446dc52698a8249a29d2c15d2a054e0e39787410c564e0a825c691209546a68d18864a03f4e948d44fa1829605140b491448e8b1d1ca6447338e661d12302c6db0dbe1a2c34b86049f0b15447d04e8d8aa63e1265ec695203d0a9623d80cd01e104de651815d197904ce0998137001e10f41524e3d9d1a38f40ad8e1eaa330e7407a5517857654561a4829e834306841aa940a8bb7280c2ed8a18aa272a142f18a80aa23115c232550f8012423aa86d25d04ce0c6aa85c34d086a10dc8b65509806a513407b82dd0635434625e817d21a1541e0a2814903424514426861b0c69481e22b920693fb2a1425689fcaa0b112c2804c198f2e3062951c8672545540e0a78e66aa03032c0b280eea9ff3adc0ab8e1ea9fb213431b54fb871203daa7cc425083949d60629274a9ef1d1c227863c8d331a6423f513f891a14aa043c035010644fc04354f587921962a79c16f201553c61b283a6a9df0b5c16d8246a9db06d405954eb8292034c35354e984f247faa73cfcd0de21b0c280511f807a5164010804f223d52ce16b94b2a9cb361410454e3842249929f5d3eb109e1f6281bc14f03a640dc046541380a2504a928c43114893e6e0b081551cad1dde7cd925113f61a343bb4ca1899e113264fcc9f19420c6aa70c183075118162d88604a9bf0154248842289b712dc26d42e985d20c6aa6dc2ef29b55376012801b01ed536ea4090a0a9b30bac02a54d78db61b743de54d586ee28faa69c42521f553469ea814aa99f21341e787baa60f109498354cd8c12181c2bc85b0a9970d347b9c15501f63dca8ccc71723314796a5c819323c95326261817709fd5036177940c880b0854202514782e2130c8a354c7a8da22b28fdc14f23f5366e065917d27ae32ec1ac8d9a80cb09d4032923a8faf4fac02287d6a98b0624a2654438a82510a8b4d169059d530e225847322654e1629d93849ba706ac6e954c1869a03eaa5fc047017e522c8644e8d82aa053c746529583124a52a05c16b281552f622e93e6a0c3053c83094b8a9770f940ec4cbb881608640154cb9997232ec3fd54b9829e459a322c6450a1d52de36385b0a96b411c3ad54b386660c6aa58d45b27114bee01d92faa95f49241349270a7b70ba4079507fa7b641faa56c0cd08fd52ae1a69252a95306ac05c54a78ca61802a52c81f06c9528e0c788a2a7b7005c05e93daa94302cc00f80ef0666080aa4fc2eb01e5527687285309ab719ac6ad549ba3fa) (q (ReplayFast.packedGroup 6 0x470e0ef945c9d77154475d43e987660fa2829c40320a5227e552889e992b167c64a4c4b8196470a35ec6bd189534862298d20880b184c2024049809250f2a0bc017282d4fce05f93f2a6371b0c9fa52d1865e4b425dfc10d177d32a60358ca89a2b1a8c68a434f83124c6a169c2d3069d477e01e91de9833306461b534384ea00b491d88050fba002c9a1556f8a9a4482ab6c0cb23861a62ab4d03911811f1e3b086548aeb12e40a98139026a137442c84df0fc60eec37e84790aea0c9c3e35207805a481c460556788ba01148b6c53d22d95576221852aaaab02f4a8fc43324aa3e2a8f8c04d23e151fe201947ea9f7485471b509d808e432405f909ca9db02ec7fe52cd805e4b32a5dc2ab245150862cd9420992b08642e38c94a93705e487340059f9e001427b521988ae4862a34c2ab0c71515632a904923494f7e1f28f20a6d7125420e4bbf8a3a3e225decbbd178e127c5df531d85ae0cd484652b594a6189452652a3a5463d5c7af867b1df14a8e9518ef70cda3bf2951c6750ce23d6a94ccfc301dd48160b0951ea3671d5428751878d162c24a234bb78f3a2eda628c7830f161df46124bb78f2e3142352c30d0d4a1252327c7830f162eda2bec64f04d215f21acc4cd06b10a7614e813aa2db526c23250af8e7642ba898c0bb25f943d60098fcea1730ab487a505f808e53b281dc7ed10c53f76a7681b516360144a1780b69a5706d42964d1b8ac2346a694c407084e239a691d4a303a534861568d0f8e7a4902682c56d14fd340e87687e299c3055c4604cc582e64c42661c44f240932fe02380b8996709942bf85d0994b062406594fb22f9328e2f491c680eb041420b812b230e1744037807504ca00aa64fc33f0d821ed43784c9b8f2640ea625c32305c91a66065943f0d162c2440f803710361a64075811f0636511c10b824d00561b3488546998196207c870940d08fe11ac95a468b8d161a62611cc231936307c3c58c4a99371e243d08c2698471e743cd87831845325e01e936a8207040408180b2992b18642c14c8b8f461952642c4bd1d5a417c86b4c83816a0f440594c7f806e44c40424c79889e1cec9204c6d82ae0232635c4572441319e2a994ba903b1b0c37847ed8fda20748b64c5b80d6336a52ec053083d1a8e679806b0d4643a463c409586160bfc5ac80950b460a62351ccf300d61a8c01e8c5b14ba319c62e4c698d261a9416b82dd08fe03da633c08f240e2a946694a5d80d60b5c16e812314ba05f46204c5b85ae0b74001802d18ba048c620814d02f605f40b28091199a338464b95550fb131660028fce8d4732d46638031011e46b443387dd20e21f647e0806b0d261a9416b866b19f23164670938b19ca1a8c64b815714ba317413a806500be044c0048f8108fe0d34079817b1999297603586930d4a00d423f8a5c98b301ac16b82dd02fa316401a8fdc98b3113c01886a5061a317413a805f0fca00fc669840718b21254a3946a389920b6416e86a2812b0b6c16b8ffd0556439c04a824e98b3185c91e4c57817a492262ac6f10c012e6e16d82d7007a09325acc2db05ae00ec1558246814f05fc0534b41861a2ea2552c2db05ba101c98e4a758c2e113c91e4a5d82465152518c29500fd28be5328a5f06d229c2351c1a3029504de13a87e480d701ac552413185520e9a035ccc70cfe33f4351806b026204dc0388a2f0c2e0c2418690dd0cb21d940de4a2f998e19ac67c4137998e19ac67c8cc70cfa1a8c30b813708b2115c32c87651a5242e46814137826e46b44338ca5113a185c09b91ad10ce1a8c65284650a8a444c6904137945e04dc0354a2f826231e209bc0912476053409b82a92ad91a8e5188ce100d60c2c6638309058a185c33f867d14621a8c035830b198e0c2416286170cfe33f49a082a9194a04c45178c7919a632d422b92a324751a8e35186931a56348c39e844f268218d415485ae946332940988a5d1462219c8d6932d18f12976652855109a2331c33e867f06160c2416282bb026210dc22b8a5d14ea322c682932d080e014c3f090a30f8a397c01e8cbe94eb0c2c18482c50c2e334c517c6a5061a28ba52ec2ff061a34ac68788a7025615b40618c6b13ff045c4ff4a31913a3292035c30905fe0fe4098806b055e333452e8a31198e32941ee813105b231fc0ad8091235a219c5a080c314c64e241a68d031636326a52ecccd026201ac157830905fe0fe45a08cc7194a33341ee813100d60abc10f830905fe0fe416c82d701862394ab48a5d14c618bc315863314ea1aec1b7834d198e19fc3898457194a04c45ac8c6d19223f5439d8c8519064e148ad889c96b302443ec87dd235a213c8388867198e19f43358ca50c464e245ac87e528d24e825accc551faa319a5a0ccc7194a0f7416d82d905ae00dca0188e512f626341b889ab0c5e093403d899c94630abc2038053007a428a035c06b199928be2e091d1175101ae6638131194a0c2417f83f907ba290c4ac80c300d62eca4fbc2a90b4646ca098c131198e2a94652803306120bfc02380bb21464e6c1fc8ccd03930f744724131998e28c451782ad026219dc6344131998e27dc5188a2f055a2d044fb8cc702620bfc185829304ea07225aac039030a03ba0e4cca505fe0c3409581c8945f28c409882ff061627dc14986a30d260b5c5aa8c59145e) (ReplayFast.packedGroup 6 0x2cb40758a9707fa4dc43818d9309fa48b439d8659189b313471f8e671c4219846ca815b1c2138866d3815b1c41399e0a881551b5619846de4e3f9dda198471f8e8f029e375a626cc4d1e39387e7338f1d02be056470f4c378a7a427a617cc2f09aa136461b4c2f9856135c6174e679e3a3adc0a88e669c7b0bd406b80e705ae4e3465d844708924cfcadc4703829a03ac3818b2d161a0f1c9b88a97029a13f45a3cb472bb23a540a88e44968f3c5c71b81531d0d1c0e0a680eb066e4d743818ff9245238f4117938d00ce3eea381c14d066e4d748738a970d962cb458683c726e2039c67195b70ea21a743819331046a2d1a998d5b719c62c341e38a97165a05349b883fd0f62573c19b935d0d96439c3a887030d3a039caea8b47815228b432c88ad09362d1c9988f1e968f46e45a395d6abb3057c0ac8e14abaf3bd433b8f50abab2a5c1fe87b1066e2cb458683c7029a4dc48ea8da51d69573e0a6833726ba039c80080a108824754509822f2b9e3ad693d86091d692e1e0a68b872b5936860aa8dc695373bb40b081591b292a5e6718b0d078e07ec05b4a9389522a6a516c4430a5928a62548a28944b2a5c5498a2d0a0e289264ccda11e312a4e284850b15252c3619b83f929662cb40f281f126e207fc36d86e103f60fecadb80eb161a32647fc84fd18631cec15a8c30961b525436d86e11619338eadb8b2d01d60cdc1e2959f07f252cc0ff81e503e21b8436d949526e20b14aea8b0d1933333c6718159193157569168654aba707940fd80b2ab7f0cdc17b938d0d1e0872a38c1e5078e06f264ec3c504ce52ca586cb0d159256fc1a68c9c9667015ca384b118f1e2cca587cb932b6d2c365868b1109522c3a6fec1fb143537566d18dd502b237f2ae8c217049538f6220844709f5313671e8c4cab9f4e34037812aab9b05540b08e64aa0b1114a8255cb94a60dcc5204f879e2a3e1c0ac8e5a952f2a5c548850d144d5726298856aab8f1bc49ad87b509f9540eae395031b45571eae38e3b02b63872ae3c155029e3a2aae0c6db0dba1eda3f9c5a30c111c6e38d87f31e391c6e38d87191e912cd659987950efa2cd2599cb3d0f362ccaa61d4c30cb12c7658e8b2709a62c7a75aceb51d1638ec0a98f269d6b570470e81591d69571670e948f1d15570e81f9532ab83057c0a88e6496472b5c48c85df17262c8a59cc5cb0c2e56dc32c4adf967217a42ee8ade96732b842ef8b38a46318ec9fc9230ab7f14bc5648f18ab7b01bc6dd55bb8a0215b2adcc4730e221a9aadbc6dd079252caadac0d719764e3420385d0ab3f0f1436f8269296536ee0ff812a987f175c2f18c3e9b4b01e47dd4b8f8b0a178c5c74c4d9b4a05446dd4c3b824610c261ccc3b0bba30e25c9c2652b3d2e3e4a585e513c52e365c68b93171e3132ad9c4d909ae2702acfc26b27192e1e26c84d71511193635986250c9a1b92597cb2f170e177c61c4b87970a2cbe2eb85e5170d2cb61e18b2d066e0fe21dfc32f077d2cb60f281f107862cb4805900e965b111cacf4acf87864512564cac9159e2cb42868b34959f142c2848b2e95932b2c5648507159d56c606b80e701d64e3499e88e9267e127447555afab5a28542698a10ab5b287454684d5152956aead48efb0cbe3bc2ad4c6772b4f19847a055a595e22be42698aeea71b039c9c6475f84be1d7aad1c6ff20d60af492c5037805a40daad0c61f0899567e221957ea733412491f46ed8dda2afc35f8634a6633c54229959ea55300cc05d80a49947011c21980810106320c0819330942708d4aba4419943610648238a168ebf096c01544199436106450192d1194617a450e8a090daa1b2c35795a28833286c46b875f1412471c2ea85dd141e28641308bbb0af2105c20c8a132552129c36689f5273216ba3afc6cf04761d7cad086d50d561abc50e95a3942203ac4fa84af094e285450984e927e956862ee8a190af216ba823c6ad0bc61b523afc5d50daa1ab450b85fb141d052e8d38d09092611b40a543bf8c961e0c1df86d5208e1d7aacfc65f1e3956762b1873b09f948b6222922cab371ac48e391bda37a22c202dc02f00b55666acc8f0d04ea362aaccc27704f23552acbc58d1e8d221622e8884ab2b101c2165593869a3922ac8cecf069a3892ac3d5871d31563e2bd821c980b30141b48c20ab1b14748d3558b8d421a6c26754e9805e53a28ecc60f194311748ec4b538d1a1a6c2d84b4d969a192c5a9458180520874350869b0b023282ac4c6a10d1e11fa5c7c5df171d2e362f485dd0bc62e32ac3ce9b0b1a39daac2c5f31a15560e32088d089333424015841b021e1262ac0c8a1119d39ce790834d1ce535f60c28d7caaff403c8a280cb099a45daabec30f06020a4a8f3c7ed10fd06de264922522f206dc66291e6aaf7054c8af5579801a488aabbc19f219d50d6a1a87dea83312dca3f9418a433011490c50b9858602e26bec45321710e066be8381053d212e3cb836d07ce212c9b7506d8dfa1c94623cc4720d955d619a935caae70b5c19a831aa09f08d49a44bdb84020fe25a5c6b1209e471a5a4c3e7208a471a5a3cb4717b22d242868be0968f2f6c5a3850716952f6e284850b17b555c61818315025552f602992492952030a7e9c02f1fa5517613a827b1db142be22790aea8270a1ca09543d880652f27d4c6771f51))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb49b88a2d2002434454d8da10bc1099e18783f9024607940f89371042e0fec3d887a703f607fc18b82670b9e00ac02a826b0cb619343f8852f145a439480090d10d3a1d4421487f317123e1c6ea866b1cd11fc609193712a1e1fc493384290c0e2e247d48f8e8fe330c464c464d8a0a543c51245cf91be0b2446d4267861e0c5c133933d24ba23a42d6c4a911e50eee03a8337002e0c3c1fc81f103ca07ec0ff8b2d01d613f41dd934920ee4dc42d685cf0fe22e1c32647f1842e0c5c1338e3c8c9b19341b98e39025e288c1648a208c9b28cc1648a568b9f0cdc00b830f07f2085c0f881ff01d613f40fd8317165a3bb41b98e3d193a09ac32d8b8714de295c3258f0e8b5b0cdc00b830f07f22cb40f281f103fe03ac27e807503f629b42d695ad0b9d16b619b8017061e0fe41dd9349042e07ec2d68a3a8b9f17840978a2a8b5b035c0738337002e0c3c1fc81fb062e23d401582c9193a29621ddc5ad07760cdc00b830f07f207ec5968a6b066e005c18783f903f607fc59684a914d10eee2d68337002e0c3c1fc81ff00ea0fec3bc81e503f6193426c86b506e6173c46287f113210d4e1dd8352932306fc0b1812f1452289a326c337002e0c3c1fc81fb03fe2a542d68337002e0c3c1fc81fb152517869b88e308b5b0cdc00b830f07f207ec0758a8d066e005c18783f903e207fc07584fd03f62a2403a8337002e0c3c1fc81f103ca2cb407584d70b5a2d3c60a812f06e64dc471c45ad80ea135c19b8017061e0fec3bc83f903ca2cb407586ab0b5a19342f0899106e63bb413d81231ac5264607589911726304a326c1fb0ef2135c355936d1162220453385cf86e61c9a2d6cb4316ea0eec09783730dfa311c393407580ea005c19b830f07f207ec0f881ff01d630e450a42bf8c96192459d407580ea0cdc00b830f07f60fe40f881fb04a60c5c59680eb269241dc3d8821f042e4d2c15f8e3d193a16b47108a1d140e287c50b864d143116b630191d515d90afe10b831704d638f203ac337002e0c3c1fc81f1024617549a58b2315be56545c94017857e17549a582bf01c6035c00b80750baa0cdc14a900500e601b403e822b077f24640154075857e038c00b8ce3066e01d436785cf278501d600b80e3057e2b7c1df85d52b6e0cdc93d807505ee2b3434795bd0ba2101cadf4075802e038c15f927b15be0efc15f85d501ae2c341898ce32b6e2cb40758337159a07fcade82f501ce0cdc16b8e3d197600a42d6807529852b363db8c3b07f90efe00b80e3057e0cdc9ae8ce30d96173c1df80e70baa08ac802806d00fa56d438143bf99c62c3400b80e3057e1b2c19b935d159a173c93d8aef078e56dc6d283bf1435173e2ea823b15be2eec2bc85cf167240aa577c33726ba0afc071801701d62cac57786af165217a411d8ad895df2cdc8ea8af6857f0cdc57786cb057e1ec437842bf95de2b340718017161a0f1c1898ce305ae0afc62690a7167e0cdc0958e1180ce02e259fc0eb167d02c602380b09bfb192c92c4c4d95de2b3415f80e3002e03ac1fe81fb167f28542548a10959b07fc3d983fc857f005c0718b31057e1de46fe83fc857f005c58683c701c656dc6718aef15ee2b3459f850b14260afa595c6ad0d722caa61ccc4d14212bbe57795b71872384409187b707f9384607180eb002e2c3419b812b1f760fbc7084aef866e2bbc0718017161a0c4cadb8b2d01d60b5c3629349045e1bc4853812b1c7a019c0378a0e98732c341e38ce303fe0cdc65f812a95df30e4071801719c656dc5968e1f1cce2b9472d8aef03fe0ff43bc8af915f6192c68b86838c4a56043414aef81d62bbc27e8af115f2134ca478e309cb7387c075801701c656dc6718aef15ca0cdc72d8af709522bc40ff82c915a22814737c0770255399e7768e6715f22bec5748ae515ee1decad188bd26dd399e7768e5ba692087c19b80eb15f22bbc57d891115ca1ad41648ad104564e3403682990be62bd432382590c4a1b9270fc0e3002e2c340758af315de387c0ff83ef15e23f0c8ba4e1f866e4f0c1198e1e9c4317dc9a54e1f81d62cb400b80e3161a0c4cadb8337025638f40378aec95fb41ac9a64a018bd24db215fcb3f15fa2b84325825505920afa1dfca07143e28045018a170bc60efa708ca111f864a92626c4a9143530e60718c38987f14ec29b8e7a94032854500850b143d30e65968b0d152f0f1c9b84017961a0f1c596814d26e2005a381cc3f1871005e38181ff07fa1ecc0a68ce32b6e03ac19b8a97189a11242228e110152005c00d938c9c2303ac38181ff07fa1ecc0a68c4d2a0a111422483372b6e338c54b8b0d23aa388480095bf03fe0ff43da95bd00ce55f475a4c4d866e03acadb8ce30e0607fc1fe87b3152e1ed40a68b0d189a38448ea8e3f1c3e3c7422892ab102a369403b860924f63af40a88e6e9c7f114c31a4c4d866e03acadb8ce30e0607fc1fe87b3152e3134708d229168d313619b80eb2b6e338c38181ff07fa1ecc54b87b5161a31347088e21866e47540758b2d2b6e1c0c0ff83fd0f661ed45868313045e08d475a95bd1c79384631182b0989b0cdc8ea814d08a24aac32c881500f201dc304927b189a38440a8937d1dd93846738865f1cb5313675f865f1d552a5e0a68d932a0a19646268fb323aa113c31d4703829a2c341e38ce32b6e) (ReplayFast.packedGroup 6 0x36f23f8c7ad002e0fb43f845bf810e005c1ca864b0c8e287c2df8bf52b3e313a50fc289002e0e5419b8a1f17e62e5411d825d052601dc54c4a1f85ae567c7df8b62906f20dc8358a1e94430cdc00b839507060e4c1c880870ef21eb45748af715f22bec35586fd077a2884457906b0eb6345c3238ae52b3e2bd2510caf714022b442d58aec8fe31b7ca59826b0fe1287e00b839506ce0ef437f8353249a4d343ad812d0a0a51c45a6959f0c8e2d422dfc6af140116ae03e8dba87730ee400b82ef0f5a0fb40ff80eb05121b3c1c88393072a0cdca82855d02564d042d586970b6116ae00b83950726541417780d701ce0a24367833705ae086c0e88a210b550ee600b82ef01ae039c3d683ed03fe03ac04382890d9e0e441c1839506ce0cdc09583b900f201dc03387f10c0e2e24692821b0b5d0ee61dc88dd14a2291c362849f0dc2292215fd33f0b7d021e04387b51f85021e00b82ef01ae03ac07382891c421b3c36d839107260e0c1ca833705ae13f4043934b1f86221c09185eb07da1eac10d8a1f140e17845148a270576196c5ad82c91cfa38c4787814f057d28a66e38a2705760af432d8dfe944f256c3628b9c940f35f42d8499187921dca362c3c5193a49722dfc40b088248c42d844d787921eac1ff428981d60a221d8c03713210a261d8801707220e4c1ca833705ae16fc50386c503f60a2426b8a2b14520ffa144c0170726281c2df8395051217866178b1c85131b140fd833702560cdc36281fb002e0ec41c8839301ce0a24054844314560ffc3da85e1144e0e0ca9b8a070b7e0bbc03b927b15da561c0a98e48944f005c1c98a070b7e0e545134a2b87da15b2144ca070b7e005c1c88393072a0a245e48bcf09b22bca144c3370d8a005c1778a070b7e0a241d885e107220e4c1ca82d71b82378c94984d714560fb4514c7b5145128ae0fd856c944f2c8461684d91879281e1d885e11e923ce42f3c6771de514be33b8ec8814300cc05042898d8a0a242df83b10bc2005c1c8839307060cdc07380d705de1814297860903f62bb439393712a6e02ac2bf91bb0bce3af40ae8fa28e4f4e94a7f460583f639ba297c5bf01ce005c17780d70d8a07ec14483b10bc20e441c98383066e0b5c5768727140e28ac30282f301160e4c1c182d7018614bc9b88a27143d28ae00b82f305de035c073808b07260e0c19b811305ae349476c8f0d0776565c9a19371143e362c513c3c70435281e2df828924f51c9e93d815702ba07ec74c8e15152e28a2362c3370d8a07fc09585bf002e1b140ff828907620cdc16b80e705de1c9a3bfc3c7078a02c2393c0470ada0fb45148fcb01691b161448a23002d0a262df8289010f3eec04342898d8a16fc00b833726961bc404383ed0f5601dc03387f10c05021e36286db002e0cdc16b934b0de20fd41f6812b29660a2404345bf802e0e441c98383072a0d9c19b85bf0d8a1bc49a58da50ef21ed43d585f109ae29345298a4114aa293c35983bd0c8e2ada326ca4914a62904525877f0c9a295445e850715f916fe2df8da50762005c1c8872703fe15b226bd5a509ae281c5ef44d789b2135c5e6477f8f221dfc5f145bf9b4a005c19b83f5025601f403785bf14470e443934a1faa6e0d647f94a0789aa2f52393ca4b14a212a4523464d94a6290452886ab0e4d16fe00b833707ea039c06b83ed0f5a16fc3f88b8d0c9a111c05a8cef24b9193600b83910b7e1fc45c6839301ce02841d883832a6e19323f8c01705e6035c0738383072a0b5c36f94b304ca15fc981871122162e4a2dfc01705e6035c0738383072a0b5c3009213296616fc132857f260656e499f8b928aff111c01543b1802e0e4c1c18395066e0b5c3f880eb2a0a287c1d88a27088e12fc26084bd11362e6407380d705e6571c51183ed145201f4ade8601242600ac2bf8a06945318247df85fe94471fc40ff8a23144f005c1ca87f103fe03ac1c985010882287c19b8a270aba039c06b8a2b2182011c51480b894570f1c1ff4a29878a4972513c017072a1fc40ff80eb07260ec450f95050ad61eb41f687b514421b7c909807d0bfd288600b82f301ae039c1c18395066e0b5c10d91f12a1e56e21dcca29147a0ee452043b181ae0cdc00b83950fe207fc51386e1267e0bbc0738a21070645f49a58391143e17841d894712a1e15ac02683ed24ba00aca598e1104ca2e3495a8f568763497c0ff84d106ce157428e83ff07620f147088a29947a294c5288a550c961aac3be8ab6944f289c19b80170db60c5c36f82ef052a2e346774a278fe207fc51383c9066e1eb41ff4a27802e0bcc00b839507261fc40ff80eb143e54141c1833705ae281c073821b078e0fb4ae48a23897a15aa10dc40b05ae52cc40d821b005528863af8294943f1fc450ac1ff21f9281e0e895b893230a14ae847f1802e0e4c1ca80eb09f9193650283bba05a0eec6d1815d1c390eee1dd902c8bc3005c1c883950c6d14beaa28e948777054c0ab8db884cf34bc6e582791b7d097e5c395ae84b71104224863c83cb01440594075945a4f342964017866e005c18783f903fe07ec03a825b04be56c203ac337002e0c3c1fc81f103ca07ec0ff83fb165a03ac16b807507761b2c9ae87a7042e039c06b937104ce3bb429785e1144a193499f805700551786719815902aa3c2c7fc8dc88a5f)) (q (ReplayFast.packedGroup 6 0x5de0bb836906ee2c4a616c7610e21034e069911a985313e407684fe982b03cca5680ee915700f417782a902f622aa609c5a31bc1216642c886681a70b7406992ea981b19e477e4bf396762eec32a4be58dbe1b6c5c44be3898a4baa5f0c4c725d529f653e8a3697bb2f8c5f0878317b92a0e54185df146d29f62f48a8493fb27f453e4be38f121e6c5f14bd7861e17448244bd58ede1962572c0f515ca4d22588c341162122d619388b507cd2f4e38086bf0f461d2a5e8c3c703be0fe21f5c3c5179d09f6166827d05f60faa5e7c1fb22112f36383875095572aac25584af17a52f264ba879312e52ec68c58025287d2eb62648d2a973b041408085308fe30cf41e287f1063604142984697878e0f1405b42e185c21a5c2ca43e78f2e0b341f343c18c5e0f021c7c13f079a0e3a5ccc39f14252e561c5835c970f07c48844b7586660e441fc4b6386560fac822904696bb01542114b51a29602e25a7c32326c52d3619f86f0969707ec7e440fd81fa4b825a1c027003a03ba59fc33307220fea59ec6df04d20c6a59dc65504d2196259cccb30ba2102c0154b2d8c2e1952595c47b08fa464a342cf492b2e3b522ccc7290c69165e2cb86850b312ca630b844f1886442c0e88fde96472b7c7ef4b218fc248ea58ec73d05de0aa49794b1184ba1fc2587c2a90c6d2c36260850095fb06ac1034af795ee42ba57cc3f51a352bde946920e95eb06949c74af3a35a219c94d4aef8cee1a8a314c6290c5a1132572d51901e12b7e25f9420959b12f42ae8c8509f12b26199833b04992a5e2248441055a2a5a55bc441089218e212dca8b0552096a54cc2a9192d1f1e0c293108b4b112420584090b4a17b43e386a6952f2a2c31d4a958d9211fa549c7290e6a442a547cac313392a3622484410c752a2e398874322152a26abe91b4814f02f40534a6f861e0c0414c4a6d8a464b22535c255059254ca534c3650751299e35986fb0ae61a2242cd0eb10b248d426f4a61805e486a435c537096e21aa52cc04d084a021252bc67d1dd9295621892de8a4311b429084ce949f0cec12e8292948f03345234a4d8916108a523c03d03120bbc23d80f6947b112c888918e9457320c0de405780ae172c20f4a298fc21f149924a2798b2023a511d339016528862a4907a943f10c49574a158e621a9a503c6771d35220630b8567222615b2276ca03059a2832272c4ed09c9218e3d1923e90ab0cfc377483d867e1ed440e48398792469241bc3d11d111fc61e894408ebf1adc1bb82e08d8b1b0c9c846a585ae005c1c88315063222e4884435d827e0d72087c10f25151a5e446882a871f0e3c8cb464581e203d4177818c8c87121c21e84370a7a190c43b86448c87121c21b88550c85193631186078d46336a275c4eb08fd1816274847e8b7f184422f88628af73204ab28d008af312dc29b8f788abf31445db8c2889fb4de43ec44d99afa3bb21f6c1ed01650eee02993ca857f1a8c68042898abe06ac86f425f858a4f2210dc3251695035e3528422810f29841b48a6c80df153c2a98e92802f005c7dd80e680cf2cd45648f54802f048c00b82ef00cd01b673f8c3f1cf9019e00b806d07da086c04382890d9e0e441c98383072a0d9c19b82d701d6097c06b804b00de019c40d95b70dc21784326425f881611242d540d781ae039e075821b002e021c51140d785120cdc06b80e7005615ec03686cf0c0a01e42d7821b010e005c1ca87b7161e181a036c01705de01b2039c07316222cc2039c79b0f2a2cf2036c01707060e4c19b828901ae0b5c1ca83910d9e021c10d806d01d6039c27e83ff06260c3c1e383c9078a0afc9b8807309b215e40378067009a2eec5c483bb166a097c7d24579861e1d7a039c30f062601cc03786c480e7181c2bc85b123de3984708930680db0a24367801707220e5419b82d7047603ac06b869700da01cc3f8421b85121b3c00b8391072a0cdc16b81ff01d6086c2df823b01ce035c50a806d0d2e1fc61ff875f86260afc362d58f00551a5e18783fe8b7f086c0ff80eb05121b3c00b839107260e5419b82ef0b7e36ec03786970b62102c2bd938c8d2f4fe4add844f0ad916fe00b8391072a0e4c14486cf010e07fc07582ef0b7e086c2b645bfaa0a4d04a6684008b57110431d85b089b335f420043b9878a0ffa10dc0eb010e005c1c883830ef21eb41dc8a21043613642d585bf0dbe2d745eb8bd3175a2f4496883bd0c8e4d6445745bf8b560ee4510821b09b21eb400b83ed0ef203ac043839107060d9ca598253142a01645ae8bd717a62eb4968832f0bd21be435583bd115e22dc458906b102222043ad9367050116ae0ff833702560cdc00b83ed05ae3efc1dc8a210436136407580771516005c1c9839100ee0a2406b80e7066e16ac11d83ed05ae0ee4510821b0f5a1de40ff80eb0d9e0e0c1ca83670b7e52cc15f875e8b7f028426c85bf151e30341de8647249a20f492345bf82a6055c638421b802e0e54075821b07222f5210dc01707220e0c1ca8bb10f5a086c00b839507222f9210dca2107721eb400b83ed0ef207fc1448367077a1bfc41b88af0b7e1d6c4658839249a054c0ab87f10d2e086ca5946978d9e1a5c63882ef140d086e0ff8337062e04ac00b82ef01ae039c3d683ed03fe03ac14486cf07220e5419b82d704360afc50386c50cb6) (q (ReplayFast.packedGroup 6 0x1bbc2248447088210243be833b1be23b241fd831306120f241e18f8e9e17112422086570bde18d2764cec90dde1df46f88a8d070a0cec12d8449088e11042048f0b07fe0c241e48f8f8e223e5431a4f0b8892110401186350bf238441f6c20107d93b2612d86df0dba3324596866919f537c63be833b0dde096c7c383fb07360e647448747003a37c46348a8a9d13112422085f90c7138e683280ee8efb38e44a7877d04b61e0c9ad894a9c7338e43be83c907f60e6449c4e398efa1bbc12d801d0046101c18382ff067e0cf4545894b07fa1e0c3cd894f128a38e4100860900fe10a23bec25b129a1e3c3be87951296253c4a2833f1f1e135a377c25b0dde3b24744833f06763c2c4a64e8984b636847448fa3927e3e763cb894c9d931bbc7648e8f1dee33ac677825b08921104205801d004e3fb45458f1b07be19a47ac86550e0240cc7b58f9d127e0d0407a4f9d803a009c19e80f49f2f1e4c3cc89da97af164c44b87c905c51bbe76486ef04b63a3c77b8ceb19de2a2c78d83df0882102c2248fed20423e5c4d486691b761e6c7ac870113462f5c3b98f6b0a36267c24f89a09f2f3a3c77b825b0892522432b86691eb11bbe12d844908821bbc31d8e111b423e1c00e802707fe2cfc0fc8eaa9f1f080446d4f8780463d561e28f0f878e02e2764c40b080e342c2e883031d92253412d86ef1e171e3c4a54ec98b6a3a3c77b8ceb19de096c5458ec91e360f7c75e4ec98816101c36f85d115163afe1818ffa9d7b102c20389a71a1624fa75bc51b09253ad64f485e313c12f5e224840b080e2f5a755c1ff01dd3a3e12d867b0cf23bc2744c3430ddd39c636e8e6f8e02442a3afc31f0ebd39a6269891e9ccf101c730c07b085516de2038cd70b6e33ea5e4cbc912d9396e36085ae9c9f25cc3c789749c7b1e6c4d446ef8892110481086ef0d8218d271cc4490882102c7f68701208537c636e8df09bf3096c6fc90329c63387c2fb895a9c43557c6a64e1f8892110420486391be21c047ca406f80de3ce42ad8e949c2338444ed878f13b93876492878f124538463ca879b13dd383e4d987951375381e299907a9bf34d243808dba930326043c6898a9be325ac3c189669b7736ec6dfc78b0f3a27c26ddc9ad0f0626a26d0cd6313561e3c4d44d638f3a1e5c4f74c4d8f3a276a1dfc8f30f1e23d212dcda1189a0efc12d8e9f2a5e35d2626c4071e6d0efe20383bf1e6d2a5e1a68132877f368412d8e9f1e86115c2ab846510ce46b412d8e9f152e00a400e8023004e101c91d8edf1ac64284626828f084e26cc9a883be9ac743347904cff9372128c4d84cfd8812101c47984af0946235495688ea952f358c6268a971bce02446b18a971bce36ec7ad8efd19fe33f422484410fc23f6c6df82a915163b7c018827727ba47fa6dfcf5b1ebe19bc7a14dbb9be216d46b18c4d152e379c67f825b1d3e101c79b8cfd0892111c22084091b763d847a1845701223bf43ec91ad0cee213c4338f5f081e4e242328a8b09023d5429986350a521dac7ca4c4d952e379c67f825b1d3e33f4220815d029e36fc7a68e4f2216313423e939e9be33bf46f88f5f0cee3d0a6f8cdbb1ec22a5c6f38cff04b63a7c67e8d63089211042048b2d05522a2c76f863500623e543b58f551b7e024c8d6886727123d0a6dfca971bce096c74f8449088205340a791191c9d36ee77e866b1e8536e62ee85df1295369613085d29b1723c432388f69ac7096c74f8f431b42096c54b8f2102b63bf433e8f5b19fe0ff41ee88e50186245c035866b0cee3d847af8d630892111c22080af055e168c8268d8b0c69368654b8de69b170e3443d4d63933a01ec49f82c912d930e68cd8a13931a245c61c836f142625ea69bc97b06e22632696c9470bd2278a54bcf43152e3bf2695c95906d2254a694c95312aa0dc44b44c9d935223f425389a09923110400e80a5072e028a54bc66b192219dc33e825b00d61124223844108163a7c7ad8f611ebe2a5c79083fd07ba2564472899d193a02647f793830bda30e41e78b2c9a2f23841b488e2993b096c035866b19222a5c1fe8f210cfa1124223802707ba23944ce8099122e05440af8e6b1f4e3e940a49107079e38fc2f68b2c9923112468b425b99223d0c77e8c9d1a52379c05f8d75080e3cdc016867d1eb6011467f8cfd08921104014801d011e41d43ec826f0cd619dc4278f611ebe4e8482685a30b6a093431a825b20622cb2694cc9d1dfa3d0c33b949b1ebd32766488c9d017a379a64ecedf1dfa101c79b8c9101f202fc6ba4c9199223bf2649c441200532462208c9d1922400c6fc4c918882400c64e8ce31a5634a4224840b003a102401184071926324469b812321f601fc2fd8d2d1c0e124c29e8487139619dc2b28fef1c1d34b664e8ce3219634da695c441080e37c472e8d7e99c7101c02c8ce29a2f310c6964c9d993a34062038ce38852239a64ecf431a52239c00e8023080e3cdc22b812300fe235479285fd1dbe23cc01884af20f5326633e866b1f5531c67cb86651f3931664d9849d0956313e4d8933f11fd3136205840919fa33fc3994c47894a128c48549c79382271c61fc409080e12bc2518901255a26fa2d6c5ad267930f600e8409004e048c9804c39922e26341b989aa9863131cad0423f845e08fc0154c2f860a419a589c04d29f1) (ReplayFast.packedGroup 6 0x258a1afc01d004e0ff43c0932f07223e1c1af478180461e047aa83fe8f030ff412d833f067a0ccc3c0894b92d21e3c4b34781803a009c1cd80ee8efb547449c477b971e34b217cc40b0052007420085a905e2091a037ce8f00de0be412d86ef8cfe3cf22e9c01d0046101c9f793fa86bf0d7c1ff43ed80460fb2037c6ef0892110403786350b422d34224844100de18d42d085a30dde0be412d84090ef619342e987811f29174e12d8e110efa0ff417b81ff0ba51e062248313062e310c67d82c5057a393a3bec449088218ec1c283970722096c7088447003a009c38883c91d560ffa3bdc449088218ec377801d004e0cf419985d3072e03ba2e9c25b1c2200740138e3880df096c2e9877b00de0c1c17f8e1e80df1bbc17c806f04b60b244b3895111ba1e6c1dc820112c11dee22484410ba618e4037826f12961bbc17c801d0046101c19f8cad0bee0b243bd895111ba4124a448b4b010a1e023bdc6ef067e1b6c17c806f04b60b24334895119f22a2ca4445d38dde4d6c37783991d7e01bc137862f1d1e188c12d840b080e18043bd85d323de0f14a448b3f063a1df44a789e70f06278a4a7c2210d76165c44b87c905c91df64c3878313151dee037826f0c5e484c377839908921104205801d004e0f243808b3f07f60bfc19e8fed1ed603d2377c2f90dde01bc137825b0efa267c4a7877b1b761b746d082c90cd22a2c317896d294e33e23bdc6db0efa188c3bd86ef129e096c224844112e618d24a7c77d1d1e096c6778ceb1516253c6d0499f8dde25623bec6ef0efa25624a5c029003a4e4a3bec99f055e1df412084491be21df417c86ef00de3a3c311825b0816101c31789a5059219a44a5896d043e165c44788991126269c7dc89ee8efb267c037826f0052007481e806f04de096c224844117921df43768da097930abc4cfc2f90dde01bc12d84490882102c15582c912da239404c894b12f6267c31a8da10d8225cc2d7499f888e009c317838d220e26944c682212b21252e12d844908160b5c9a48da11b7618bc6fc86dd1fdd0efe78a834d1c850be62248441077e252c31a4283829e38aa13fc28305f209fa4a5c3bf1992331c377806f04de096c2248441081600a400e8fed1516252c4d2899f1d860934819870113df3f0c6dd499f843e08846fc897a9297331c6648a8b07fa110420584491fda096c4cf833f0666252a4cfc02307f6522478743bf9992331c7478ef704b60efc3178e30877f096c3778e8f1dee25cc4cf8cc7199210247ca8449088218ec7078c9f077d267e6638e8f1dee33242048f9504b6112422085f70c7638441dfc25b089211041df83fd265e39e415691191b8638ac0a78e1c877f08041df4973933a17dc6d046ef9d1e096c1eb86ef12e63bdc4cf89ee942717dc4dd49ef8dde3b224cfcda10bee1e5c4dd4973859a01ba4a7c4490882102c31d86350552396a3bac01d004e03d2377c06f04b61bbc3ba82d70d96253c4b9910b0e0236fa4b9ccc907be333a4a7c2d707ae09bc1cf8a8b0dbe0c4c18b86dd19922cb4162919e8eeb1bbc12d877507ae188c3038a8b0dba36ea3c0c7811516332462f8275196d1dd6037825b0eea253c1668eec929f1bbc12d84490882102c7d383df19923fb44a5cef30812152c54a801d0812009c20380f501ee4ab40f989db138e1e4624f89ca8f03331c62e827519691df6014801d0b4609323baccc707be3332037c77500de1bbe35f86db08921104205801d0812009c7e68fc31a320bfc7f6945e80df1e043ba806f0dde3a3c311825b0892110420584070f221df47dc86390c020e345cc879d13c627a44cb89870ae20c7c1b486bb17ad1df612d877d1b751e463be825b1b761dd4377862308121b7438086071f291e063be893f0eea096c3c08e891b751e063be8775127e01bc12d83d3247e1e0474489a88f0310243cd89a30a36268424f899f0c0b1b2430247758efa1bbc12d8a130efa3e8c12d406f8efa096c037893f1f3a096c3be806f127e1dd436d893b0d7e1e2c165894f198e39ba3bac93f0f3a252a037c77d0dde096c037877512da1e0434a8bc88f03096c3c589770dba11245458309155e195c3ce85f312e51dd6037877d04b611243ba87811b761b6c5458659198e0af467c47818c461b743bdc60715151dd63be86ef04b6008c785869501721dec3c089ef0f3e1e1c4ee877513e51e0612d8f970f261e043ba89f08ef7096c4d589a90ef61e444d68775134501be3be86ef04b601bc509cda10d2b112422085f90c6901be12d877d00de0b641e7884d0e0e0c4c88586bf1b7501be037957504b61bbc3be8695088200745098c39014a02a40ee8c931dda3a1c1f28958992734ac7d3898c9873096c2248441081618bc7d58c391f4e0f7c6638cc91fda3bcc3d084470882009c649809903d6541c48f81591c553eae12d8f8f9dda19fc78a4e8986863f32509c02301711a561578e8912b20a1e3ce896680df1bbc03785a30892110431a8023109a0f3405c406f8dde0a34143828f0b461df412d8441005200740118f8f14260aac0548095049e48a40bc806f20661a5405c918d0ad22582509c28d050e0a3c2d186230892110450986389f533e9c77683e51d0d3e9e1ef83e11cf1284e0118607017202d4061908d1f32332466783df14253e3e2d18ec9889237c622086348efb)))) (q (q (ReplayFast.packedGroup 6 0x203413f481d8816101c12a825711be3ee4478450980de1de44dc898f12fa0dc410d432f8a122752140c32f0501202e32489ec8feb191c4b847ef86ee0db44bc43e7864e1fd442487ef07ce265c140c281207e4b423f7c3270fdd0f9e19382fb04ae0f9c1b689948feb22cc40792d10502095c4f447ef87660db41f346838baa01bc3bc840b080e23442f58641136a1a0c3ad479f8816396a1d0c30d07411e662548c3e8b33186c2cc47938bd229aa2dfc4030b7d1e36229937e8f131e2c5db478788ba510a26bc33f09ad039e0fd80e68ed300e4a07474b8582504a3a4c46d14d91cce0a791e48b8702ac2e1471ba7e6460a362d4d70ed106ee0dd942a8d3f14ec3fa4685824a528232ecfc1241913be028911e87430c14a6f4353851e32e2170c55d1909096620584072b0907fe11082e083e3096446f41c1838207e410088d6838300a400e8023004e247c0fa933c82c70e2c1e7406f82c601bc0ff814d003a009c07b86c501dd058e7e1806e825f26340a68447088204bc1a98e371c8a20ec1d485010fde058c0e080eb11f901be12d81f11b4201bc1d081f104b60b5c3658e711b750e860ff814d03e2096c00e8027080e03dc07793b3074213a43ce89a10946268a1d0c1ff029a007401380f706bf1b24143c40908fd01be0ff814d03e2096c00e80271352197414384e901ee096c0ff81f113521974274806f0742053400e802706be03c21d0c6cb0e0e0e243a5435f8cba053422380270292265c1b5835f1c6e04bc49881e71f510a1e2048a95050d0d7e1cf8966850f01bc12d81ff03e226a432e814d003a009c6dd9055249d07fe342825b0f3a0d7c342828703fe096c1d084ef0cbb1e844ed43a186be1a7a1cac40b27450d7e1d08685050e07fc037825b06be13bc5e987a10f16277a1afc35f0d0a0e5412d43a18d0a096c32e835f072b1e5c3c9435f850e07fc1af839503124d221cac35f0d0a0a1c0ff81f100de096c6d0825b09de0e84365904107291a7e40e825a86bf07c412d835f1b420d7c342828703fe096c277866d8f4231321cac39513be1e1c4ed43958f3e1e344f8435f86be0e540ff828709de1a1412d8e890f42251232ec6db050e102c204873305fe3f321cac35f0d7e07fc14384ef072a1614342806f04b6197434f8cb50e960e8ca8e465d8d7e1b6c20584090e66442c5e9870713020884767836913261e344cd435f872a0d7c4c489bb0cba2b0c4a6465d8d0a0c7c037825b04423b6c3368ed90be227ac166865d101519b6336825a86bf0d7c34243958d0a0a1c0ff806f04b61c6c20584ef072a52dc4eb879f13c50e561ca87a113ad1c6e342825b0e361e5c4f2471b84b601bc34283951ac51a160f8806f04b6102c342871b0b62100436389728e3707c44d28685050e07fc0f8806f04b61c6c4d58da10c4a3b6c3c4893f044225ec3a489588f1307c4547471b89de268c3c4879b135a26a438d8bd28d0b07fc014801d0d0a1e6444983a10746093a3ccc799112707c4342825b1b42224c7e18912912700a400e93528f330a1c0ff81f100de096c27789a30f121e6c4d68bd313511a1614381ff03e201bc12d86850f3213bc363874b13461c043c489ac8d0b07fc34283a30f3307c4037825b12e64a8a342c1f112b10a1e0ff828703e21a144d5806f0e9e1c6e1d189588d0b07c4037825b124e1c6c20089a50d0a1c5c7ab85d70bca3af238dc25b00de249c3cc871b03e2224c1ca89a5129e24fc110894a929f17f44ce494b92b20e744bd492784b61c4c0f88da10e263f0c0f8806f2546244e12d8029003a25cc4ce85fd04990a1e1af82869127096c389881d83e236823cccedb0e2e3b5237ac409080e3ada1afc79704b50a1e0ff835f0dea01bc3a783a3050e096a37ac35f1ac6096a1f6c6cf0b610d7e0ff835f07da1e4c37a8749873a4d2237ac79313120c7c3a4898900de0e544f286bb04b625341108edb0f320d1437a89bb05ca17c441289eb11321974449479988121e64361847e8f3300740138ae4872b102c1ca479380de102c3c986c1142616a23c9c029003a3f0c1268749958626ea1f6c35f12d10e5636085b086bf096c3c581ff00de1d3c1d186bf0e921c044b541ff83e201bc12d891703fe0d7c49183950f321e3449289270d7e1c043a4439586be248c1ca8fc312250e5648f801d004e0b7c077835f124607c448b825b276a1e5c492435f83fe07c448b806f04b61e4c3cf8787124a247c493924f0d92246c25688f90ada247c0fe88d683ff07c448b825b03fe1e7449141ff83e2245c12d81ff0f42247a0ffc1f1122e07fc9da88f909d2246c22384410812101ca73830521ca128448e41ff84b6111c220801d004e2494280879312461b1494c41f186be0fb41ca81f1103a07fc037825b0e9e1c6c4ee878913e50e561af817d072907c61af839503ea07c40ff806f04b638443a784f51296276c48284ad1381252e3cd88f2903b0d7c0ff806f17a60cfc220839503ea096c223881d09f21c6c47a439584b601bc4a7898b03fe252c19983fa83ff0d7c0ff835f072a07d446e4395872a252e1af801d0046009cae980ee872b0e5412d8fc3129507fe1c883970732096c00e802701de03dc0ff86c51c21262e2248961878a53d2442c4071e6a3a747a98f1f110a39324a7c94f0ce619747a0494f9e7e199c7ae47818c4a) (ReplayFast.packedGroup 6 0x23a4364849b088200740518449081600a40118027050e13a499e827f0c0a0c4c1848fed056a2372302c31701fa0a0447486c904b60fec17f833f1ce223cc3c288f6862f0c5c07e427f81fa00740148023004e09fa2e9c30706260fe22e7c447004e1c1c39581491b2516b6204860489a71b24738449b81fa0a0420488e90d9213d423f43998816101c1a985cc85030a04037432d893e23ca18bc39911b90a0607e8029003a008c01387b30f6216b2085c10b0d2909fe3d987b10f3d0956325880a82ff0c5c1858a9282171414283849b11d503f612a817f269603f4085827f11e9095607e825484e71024368847e83f318944e441c184820fb20b3c449088218d48ea863a81fb042c46d88f500de1de40bf810b03fe0ccc22484470882007401185cf078a23745ba839123aa18d414088ef02ce3c7435988e306e61bf446b81c101da470c5c381f911d2236403f88d509f2134c1968d8d0e46349c13980fd1189059e220801d201e0ad40b380a282ff01bc3bc817f0ba6175447988e10436237447088f50046212c1b888e3172a02ca12ac10b11b6095447a43858892111c220840b0812009c0a49119070a252c35342f9872e0be22e9c10b0ba50be622484410c760be2425c8f511c20dec46b47819b7225242f489e882ff042c0bf87810d820074011808300fe17dc2d9478182fe4fec2fb88e68d4b20741108625131105fe0bf810b005200741268449088218d435287811d992076312894c8d4b042c3f7417f821600a400e824d0892110431a817f06ce07fc19f907700de1ed446e82b50146470c35287ef91b6238411088ee8d4b112422086350d4a1e0614088f48d4b111c2968023005200740138ee911ee4cf434ac50b11b10d4e224801d0046009c2038b3b167219520ffc8db059a23920bfc10b003a008c2038d010106109c2fb88f50be2236c47088ef050223c419086b703fd042e47a810b02fe0d4c46e438b8bba259a1a9c239050105fe0bf810b0c460d4c15c88dc86a705fc08586230882007415880a482ff042c31188f5081605fc34985b1050105fe0bf88fd149e097419d8295078a007401183530bf624c4040435391ea0a04085417f821623d40bf8327050105fe1a9806f0f7e05fc16c83a918b6008c0f080b282ff1a54182838b06a60e9c47e806f0f720f4c3df810b0c46008c059851f02fd0e2e08586230716237234ac8fd04ba0a5414988f500de252c08588fd003a008c51185fb05010d4e085869506a60e7431182350882007449343ed88160fb234ac44908160bec11d86cf0b550d4e19a82d70216188c47e825d088200740118235209e0a4c15c8e5d1ff2028c071808106a60f145ba435380de23f43dc87bf07a620742b3410b889211043f786350c76042c1a9833523a90d4e22084490fde23d403786950c6a0c9c3dc810b079e1a940858f1511ea112422087ef0c6a0c9c34a835311fa01bc3dc83d3129610248a487611f2a295c78d435385ae0b6435186a51e29042e47e88f500de1a5422484410fde18d419387b907a6101c2058fb90f7e18ec4a588970ef209740118367016645243c08761021604b41d482d9126223cc470891f043504b6205840905ae5532085c51f055a1614137801d0812058c0968295052617ec7ca810b0d460d4c8408c80825b0e7442581e106ce01bc3bc8305068206f40968c9d11c60ecc836417f87160acc1d4817302fe06f23f7c8dd112e1fbc220801d05660614051438b888200741c5892781460aca406c95906ee254a3f7c89705622372352c7ef1a6d1a5647e825d112e0cec14a85d5149e0f1447a806f0ef21124220801d0046249c31a863b0d2a17ec47980810d4a23844068367070a566c37e88e2901b0f1400e802301022034157492784ba0cec14a8a4f078a110400e8023124e028c648880d029a0fe404081c10bfa33f2493c2b311b9225e44b823911b9225e47a806f11fa102c2038927112e09647dc87b892971b6c36e87b8928b19ac4824897843e239447788f10d66165444b87c90ebe238411a88dc924f11242208635124e24fe77c8f5d0cd63cfa493c8fd04ba102c203893f124e174249fc06f089200a400e8023004e19543d587ad0f3d24c62248023016645246218b10924f0a3c680491f8bba273c253890892273ad4485c5d70bba278a482d5ab1df1240e37f85f9a96a471a193c5f9064d240620584071b4923f601180b4903b1b740118027080e109c214881d0ff601f428f851b022120ee13085f50ba1207620387bf0bfa109a3ccc305062a0a62255c9c70f3212b425589da8f3324143cc890a895f12bc481881d120112be257881d094a2702257c9cb095626fa251c4a31076272c25789d08947241448584a31205224e2238409080e124c872810d0a59126e2048407021a126a425c6b70d56261a41dc4a7094a276a40ec4a1093a2412406c441003a028c6488b86839f00a400e8023004e239499e81cf11a91e7e67e933c8f031024203914c864f1124220840b0f3e1b0411c863b0b510bee3c0896885031894477425591e64b442f488af20d60954671828084ab01bc3bc840b080e0bec12a8257103a237c47888f711a21904923427f9a02175446d801d0046016404185f70be223bc47886b30c4a09fc11088dd11c20c9c10f9348864f0e441c388e511c60c9c1d9884a84ff)) (q (ReplayFast.packedGroup 6 0xcc43c2910b0e5607c419389410bbe3d64ad58f5d0b463b7413a8efa83e30cc41af8785221609fc0f8433188921b7c36e8c43136e26f43238cfa83e326e4268806f0ef21bdc39589bb0d561c8c46188b325a225040f886d5238e0cc44be80eb11fd09fe1af87850a1213a4269827f136514264dc840b0c4640242ea86cd06be01bc3bc89bb0a1207244ad8919038225f41bd821a8a1301bc2238441081610244dd87b718524064284432b86be0cac3f784ab19de1e7a3f7c32b06be17fc36f879f80de26d431289bb0d921cac885878599b62bbc663432b86be01bc2248fb30812101c79989b9136a178c7ab832b05c2124ca3e8f5086bf01bc3bc8449088210241af82b908fe09cc31a86c3137626e44da897d0bc6086c1bd8377123226743c2895a8f2727ac32489748f231d8c872830d22150f9e16683e68b571124205839105de16aa3c2c0a5072e4ada3afc0ed09fe09ca3a8c1f913851cde3128906871b4f1c200838c8dff097432b44d58dfe272449284d513b91bfead98e6912351ab600e802701ea1ab489246d1860a454a357c5f70c691ab600e8027203512ae20584071226342c3bd449b8812101c24d89c70956276c24e92ad13a11a5603d82988d0f102c2fb85a88bf3087c2fc935f0ef919b647c8923094e2472304c0a5080e109c214807b0c01181669589548bf3102ca5b45dd803a009c2e780ee8bb3101c21445cf814a101c2dcc079085114a622387630a5114364d582cd1299142e35b875f09d749fc39244a9a3723c521cac401072a4f1a1e0c2cd12b10ed648782cd122d0e8e1a68954871f0b244a8438d8efa3b6212dc5cf0f7a096a197c37513be0cbc49a437586ea24bc283892c86eb142c28689ca865b111c44985288657182448085fe862f20744a343138ff6182213ec40b081209f2184c077261d0ae62049484850f1aac19591bd0da90a061ce92b684ff224c67f41f18816101c2ea85dd1a1626da0e4c4090d9a13aa07ec49f095a313a052c0a504b609fc07e88e503921e7447986bf1ce20bfc99d41cf8816101c41d41c9814a096c13f88e50f1623da052c0a501fa112420584090ef21e9418b81c90b6a195415c832b03e20b5c365828111ee362c1db8ccb15261a9c37b875b119a22cc46e8313039d0a060f880fd04fe0a1a0f8c0a501fa1e9447b82b9039216d418b80a501fa1e943bc83b703e2237414086ff11c2362c2ee85f883e30ae40e48779061223840f888cd116617748e341f1862e0edc15c81c90b6a029407e87a50ef2362c47185dd0eb6471c34388af113223742dc838d03e10c2618b83b7057207242da80a501fa1ebc3bc88e10656102c1b48891169221242ea891310521b1c2d7821f26c10ae605280fd0f5e23ca0e4c0a501fa1ebc0e488f284fb0b5c0ffc6cb0d4d07260e488f10dbe09f40ff8317014a03f43d287790816102447b88e111b60edc8e3922b116e345c40888dd05b21c1c1c686a711be1b1c3f7879283ff09f40ff86df014a03f43d28449081610244808659198e1cb446e831701fa0e3468b8eec83ff0c5c05280fd0f4a1de413f81ff11ba240414088f711c219041d98902850f07fc5cc88dc84fb029407e87a5062e1b7c365840b08120b5c35387070bb21bdc3bc840704fa22bc83588f71bfa1d6cac188de84fb03f436f86cb0816102416b86a70e560c5c19587790daa1abc40f88e88393029407e87a50baa0e6447840a584fe2394014801d0046009c99e8309014a03f414384f511d2102c204825b0e6e1cac0e488e104fa0da447182d90d4e1b8436d832d11d509f607e80a50e561cdc39f827c850f029407e84470882235c27d86c90952096c39f872b039223841ba827d999a0a1a0e4c0fd014a1cac39b840b08120b5c35386e10db6128c223844101c620b2085c7010d7e3e42052c10b0052009c00e8023267a09fc4728441014a028c07e87a104b6535c0e488e101c62e6403f8d00839309fc47287a104b603f400e8441014a028c1d181c919fa1afc13e41c981fa007422080a501460e8c1408369039109f613f88e501fa102c2048cc71dda1a9c1b4870711c5073e0e088ee821709fc472827f0952096ca6b81cf01fa23741d1810b1dda072678a86771e3a1a8c549410b81fa073c46e827f0952096ca6b81c9037e042c13e8a93050203f41d188e30e0e0e3c5e683c111b21afc47783b516c623ca140c0fd11c60e34ab5427d85b2238a085c27f0952096ca6b80fd06d20a040858a9305ae2382085c0fd039e23741d187510e0212a407e81cf11ba0e8c15c821f06d207240df8029003a008c013933d11ee042c470934d01c62e640e088cd11a6235446d88ef101e40bc19485e504f917661db83b31335173e3368e3d134507260e484a9861223b20e4c1cf01fa07241d188dc8393072425488dc839309fc663806b1952072478a44a984fe096ca6b80fd15260ad224dc4ab138e4cfc2548790850303f436588e0839f03f414081cf0d921afc25541cf893609fc14081cf041a32a407e84471ce223b446b88f70b9e042c85e8cae8b9f102c204872d0b9e1a9a24dc8ed0612096a18bc27f11c90c4e35685d90da90c2613f87a111c90a1e0148027003a008c99e80fd088e102c2048e710d4e23dc85e810b1e310a0607e8029003a008c013933d267e0d7c475849d11d109fe18b80fd0502) (q (ReplayFast.packedGroup 6 0x9ce16b84470882126c13f875e82ff04b407e80a5080e3ccc79f8457085201e40b18de302fe103c20984810002381c251417f880e3ccc22b8cf705ae214442991ad10d2023c23280310a66152476d82f509463d24274910a82c702ec052412f89563d5a096c0fd014a11242da835f02c604b41c58f571e7e04bc0e0860100f60cd411a8ef90526097432b9322825f0ae44b489670d5604b41c5835f02c616d407e8f3f0c123d5c67b82d701fa01bc3bc83ed0bf6087c2d289391eba095c500866b2b8504b615c8449088218ec05282b900de058c097816706661efc22084490c6a0904193812d0f721d842038763033214cc37b817f04e60cc478a8ecf050e02649a28dce866309cc0b1844108920ae431a8327025a01bc097816706661ee43b1840b0d9e102480c80a50f7e0cc40fb947b014a0ae40378163025e059c19987bf0816110422486350d9e10243dc901904e60cc40fb809904820c9c096876301fa0cdc18083050b5e17ec0bf81bd057201bc3df87b90dea029406180590746327415c83e706da243428681c71cf10cc648b891506da2492139c1630882112415c863504820c9c096806f025e059c19987b90ec61d8420586cf0812406407e87bf0a660cdc18083030b5e17ec0bf8447003a009c203814d029203c41398429215e016444282c50b5504be0b1844108920ae431a8241064e04b437b80fd0d9e102c2d785fb05ae01bc223801d004e0d9c1988391073a0e1438887bf0dea1d843b185cf01e205fc14380fd02c601bc223840704e610a426890af00b204bc77d8f350df23d4a097c0a5057216ac05783a3025e070c73c866b1d250f9e15c85b513320f9c49e45ab8c920ae42da893b0f260f9c4b643a3857216d4499892b07ce24a2143c2b906be01bc3bc8923122e0a1c49243278882112431a86cf00de0c1c4a585ab02cd0ae60b182d70b6a01bc15c817f0e7a2a4c1838cef26ba168c1938ab68573058c16b86cb1ce20d7c2da8449071619547ab8f5d05720704193cb990c010ae6323896a82c70d7c03780a5081610242ee8163064e33cc67b82b90e5a02640b68f1d1c9640541d1432782c61ac42ee806f014a1cec39e838315260c9ca6b46b181fa007401385ad0da90c9e0fa85d282c702942ee86b101320ae40bf80fd00de1124220840b003a009c31a87ef19d633bc3fa807901ea1b340e485af22161efc3db82a91dee058c3b0876303ea3c6c7ac8f4f1d325044724917d064d1fd6203842d01f91fbe07e801d004e1b5422084490c6a072422084490c6a168c052809900de1efc1cb82ae857317740a6835f0b6a03f4052801d004e33cc67b838b1bc63d5c3f786010fea35c403c80f50d9a072415c910b09d2128a3fac5b506be0e2c7ab85dd029a1fbc30084071e6633dc67980fd00de102c00e8027008a00b446087dd20e2017408980f50d9a16c42d2893e8fdf101c79980fd014a09bc03d8d71008a00b483988c08d630d7c037877912ce254c4b486b1151a0e2c8e3821b116e22c41b3880d1a52223441392e3043e1fbc82c89628fdf2d4c567438b8baa242c6dc840104720e2a0bfc90b0baa03f4052817f1b721e7e03d91aa8bbb177407e47378892110436486cd0c6916de203842701f90d7e1af80fd014a101c2db85fb1cc11be62438943059a26822dbc35f0c4603f4205801d004e16dc2d883ed0d9a1b562e780f48d2b176407e4683814a008c0139191015e04422dbcdb906be165e07e806f08921e14ad58c430b4a165a1afc5b506bd096e3658e7104b516a607e8e670149165e79e85098cee3bda13fc06f08121b2413f847e87072c2424d435f8c1203f21a9c06f0816102465a8ecf196e1cb2198c06f0816102480c83830f710966037873d199a333c549417f8baa01bc2248441081610246dc863b276e1b1c39e823b02fe310c1a98a930f4e40643028ccc82ff01bc0bf85d501fa02942db8a9305fe1a5212ac1ef09fd07c612a87f512ed03f60f889af04b203f2193c4490882102c79e8f4f1d323d1c2d485af271618ec1559079182509660f889af18b201bc3bc84490f6a1ea43d7899d137a26ec1db8259110e25041668327136e195432385df248e233cad59368864f17ac1cc425980de1ebc4dd87a9137a1be43da899d076e11242208635136a18941938f57066209644a082cd0d0625bc32c864b1eb90cc64de8449136e19543238f5c864f17542eb8399136d03f607e89b884ff1cac88541f18a120c9c13f835f09a201bc3bc844708820074011833103e21e1488588870dee1cac0428941137603ac072897d09fe246435b883d0f520dec4ce89bd076e22d2284c32706be01bc22484071f660cc43cf878522163ccc27489b1090e3d442ae852889d301bc204840709264394086876321b10cae39b890c84ff09fc193c6cd0d860caa13fc35f06621e1403784490812101c885827f0ec6124c4d883271f661e7c269cf33090e3d42193c35f0816102413f9019131e01bc198878522161cac4dd8779088e11040f887ab064e1ea44ce894118520b344be86b7108d09fe1988785221609fc1cc85d509a617ac0f844d386be01bc39589bb0dee0cc4268877908923ecc19589b50f3e35c412c86b312821c8c46188430b2e09d477c427f86be26f4198806f089226dc32a86471ae609fc7d9879f1eb909fe323806f06be) (ReplayFast.packedGroup 6 0x21940ae91ad109e5124046402380de04b400e84490f5203f420384270be2195437381450db6111c2048023004e5634872830d062a442c388942f0171009e09680fd080e109c2fb814502fd00760148145025a03f40378449088216dc2fb86e70c6a07240b3801d004e073c7a8817f028a04bc252849d065603ac0fc81c0839f1104224812d01fa16dc0a285f70c6a02942238407039e121c799812f094a14d42a0832b1e5a095474841cf80de04b42db86e70db603f42fb81c902ce007488586f70be217540a2877913a6272c4e689cf0a6a18942b887230b26210c461401d8052007420382d719a651646728cb5090e073a0b3c1c9025a1b6c03784471d5a14a4885816719f1072609686db00de102420384930f22224a014c12d01fa0294203807b0bfa10b2013c145025a1b6c07e806f08921104014801d080e17dc3738635049a442c29480271db63b4476b848702ff274c31289cc804f01bc09686db0dce442c2948029003a03f42fb824d088211240a28635088e1024013877d039e072423f817f01de061c1a782b6839f25fc4e68221128507262208449028a18d420381c10d4a134a0e0c9d7093a270a0bfc145088e1104204847f01ca13fa0b3c145025a03f4224844105fe1a4c37985f70c6a33cc3308cc6828b04b407e806f014a11243d187af065a224c0a285f10caa059c67c8ce503e202bc1974167825a03f403787af0f46224c36d80a5080e09fc2dc84ae828b01bc09687af0f46224c35f86db028a1bcc25782ff04fd051607e80a500f210c2097c9dd0c4a275a096c0fd08921104203812f02ce04b431a85ed084d04b60b3814500de1efc09680fd0b9e24244f4814502ce01bc3dc86f5094e273a0b3c145025e04b412c8167134e05fc16b82d9130a0da44ca417f825a059c0bf89d9025e01bc39a8447152639c437090bd13da273c2838ce682ff04b40b389e9025e01bc31185ad0c0e271454986e1093e273a0b3c12f00de188c36f860715250516097806f028a1ecc39d81670dbe05fa0b3c06f028a1e9c09689ed025e1cf439d87b302ce05fe1c18a9282cf029422386e1217a174c67381e906e9051609780fd014a112422081450c7618d40b3817f038207243cf8780839305142208449025e01bc31a816702fe0f2436e80fd081600740118027080e073c2e68b390ec20c2c88587370bba072405241c1828a1104224812f00de18d40b3817f07921eb436e80fd014a111c205840719d607040e785cd0ec2442c39b84f91e8e13540e4c1f505f22e1c35641c1825e05140b383c9025a0294205840913d626140e0836706f60dc45e78921132a07d480c87370d59070609689e900de1de40978167130a471c4588827064a27ac35582e282ff04bc311812d01fa01bc3bc840b081217542d085ed203227a44f58985132a1bf41b8959a828b03f42e7812f028a059e1998449088218ec1c88166828b04bc03784490882007401387750c6a1edc0e480ee825f04b407e817f025e073c4b2412f825e05fc09680fd028a17b44b24145825e05fc07e806f014a111c220840b005200742048027080e484c300824b03820bec6798edb0efa096c199827d0f6e173c1008ef904e623441e28bdb072602bc34180a9028a124c6f1855d0e4e244213ec40b080e3ee477c8273871e24e212dc17f03820bec097860100de102c20387b91f72467c77c41c182fe0074014824b03823b6c2fc893907823be20e0c17f025e484c00e8029049601bc205840903820b5c365935f0e5a0bdc12d83370b5a23ec4ae84ad12cd07060bf812f242618040e0801d0052092c2ea806f0ef20294203877d12a63b441a98cb504e6442c37b87070e56181476a896712d625548e3836f069622bc488906b03ea1b5c3ad94191ced09ce0bf801d0052092c3be835306ce254c09785d50d9201bc3bc80a51d86259c49c895d238e0b241e088b112a20fac41386bd11f5070600e8029049601bc20584070e021e9c7dc827d233e1df4761412f82fe01bc20584070b520e543bd812f038233bc1c682fb0b9a0e643b0827c838304b44b2817f81fa101c21481c1014a05fc04c814d064e0a1c0a680fd014a01e420380910fb246b44278867057204b422b8272864f03f40528079025a101c7998de308ae02443ec91ad109e219c139c40f188e11920bfc0fd014a01e40bf8b42838303f420384270baa029479f81c10d2a01e403d817f0816007401380f504e61b342cb85b084e700a400e90688383058c34a417f81fa01bc052840702fe337c21482730382158c0fb8c3c838305fc20380fd038210a4795812d02c6376c74983270fb2213c77887df21da1f844208cdf04e614cc05280790c12073c16f806f088e0cc404f8f15081e056c1ee8481090e0df4895866d1e760d240c7855d10f50cc666f82d700de102c204872d07220e741798385076a053c7214327a4760244769815b283d096e16b806f04b61efa140d38b1de905fe0bf81c101fa029420384270c1210a436f85f501760a0215cc6771ddd0a0603780a50892101c15c8dd904e60c9c22d84591e6a3cbc6da85610aba0a045ba8e911e5a3bbc0ae83b4864f14cc037840720f6119401888671da246b417780911e2643340b08e910ac63cb215cc12d08ae0ae4209885310d2119429982728573000422b82730a6641ec143c6771b85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c3ea87cd1046213c9d085b5095e3c5c690867f1e9912be13a83dd059e0aec32b44ab8cd634ba24fc4a310d241c44338fd7093d128e3358edc893f3f4c9928d728937126c786449d8cfe3e9224dcd250066114c05d804721aa2054195939b0866320c1ae8e651e4e407c1ee834d236a298a24cc0330176328a23fc76922f60cdc9ae44638fa2299a22fcdc70cd637fa226c7470c69096612c8e908893115c51044478a7a41ea220c5190a4a1ef211fc659015e28b200ec01d047d10fe00e8c30885b0074314440b803a1392204c01d1cc5101e00e950c821f007408741b7803a06da07fc01d01fd0fb600e938c87d700745c943e7803a3f7a1e0c01d09310ede00e957e876b007488743a3803a29d21cfc01d28410e7600e916a87330074a014395803a420a1c9c01d0ca10e4600e8ba0871f007496d438d803a428a1c5c01d24b50e2600e923c870f007492e4385803a45da1c1c01d23bd0e0600e91ec86fb00747ea423d803a08f21bac01d0899035600e80d4866300747d6402b803a00aa193ca2924750c563b2856684b30c9c12c427386920d348be8e14802f0c5400b92f084b73aec75c42599d3609cc1ba801d00d6096c2278747194e39e412c86170cfa18d45918e9884b7115c73c825b0cfe3a7c39e837b066239da1bdc2a9258d0dd60368dae86bf0344975435385de27da1a5c66b1b5509ce03682731d363a1c6d78e7903f23a74653806b06963a54826825a8697058413ec091235a219c13e4255803a113c7ef8adf04a909ce03682af069609cc74d434f803a4c52139ce7904b219fc139434b9cee01b422b8daf066300c4856907a865f364c231432d8ada14aa18bc34d04220e02136c67d1db101b618b8ff900d9088600e92fd239e011c01990d508663ff453a81bd060a0c6408182f9146101b61108033062e01b49cd826c864f19dc73c406d9cf23a440368221062e0c9c503832b803a43542298fdf02822052193c45700da088418b8e151d2a0cac1938e15062e088474a913b065600cc02384271f950cae7fe8e9b05c63a1a193ce151d2a115c0358e87064a114c1718e9a864b007489d91cf0066435421992a90562185c621901f052246342c08836844308846a24317844202ec6a2430d8e1e0d8a0f8c4b70a6e137a036c1f100d90b8e21c843e83e319dca30406d861a3fe41868e9108063a740f8866b1d060b8c0368e7f23525442186c2210176352c6a142fb88e24baa17cc01d0c2e114c7ef8a75039a2b7c2dd8e3f1f660bde9cc8b2c85c7114c74280392736028c776814d05c63f7470a42e38c2212e41a687ed0b7d0ade017953c84ff46345a8427d88ae49ba139cc791d3d088673c86771d36088473c4255855e21ca110c2731d2209547e987cf100609d4017867f04423a7c30b95291f6509ce73c82550cfa3a6473b806b0b4619fc12c86171f6632c4826425584aa09b65038e7884ab095474a8e9108ae49bc43391ad218636ba12cc66b1d3909561108e911cf2096474a845704a9096612c82659cf2096e33e8e9884b34b6473b4255a6ee3f4a110ce9d03f319ac73c41f18cd639f20e7c1610ffd073600e8617089e2c8c7f741cb8d22133a0e4c16526e102c605f80b0838b0e7c9ae41c384c217bc5dd41c1838a072c0e381c3154d05fe366918882cf485c1c494c882c700740b884c30196312c2289176828b113c9d49146825f0dc41b78a1c825b3e3c79040fd803a0994135802a814b1e8c557406f8bd62eea025d27b17762e22014c4870a1d009e025826c80475174788827b04f23b2a00ec145014a007435480fd025a008c311868700de1de4224844708821024014863f062e11fc09789e513e6009c2c8858b067203ac0768c2915760cac49287b50caa27acad489ab04ae0edc0e69022825f007435480fd025a008c311868700520bec05286db0892111c35986b70e3a279c4c182d70672442c55d87110caa27841c386471e3d029600e86a901fa04b401186230d0e01bc223844108121ea43d1802908fe30a401386b30d6e260a014c01d0052279435c89c88053007435a8028804f00744f286bb1311008e037812d004e1ea40118145003a1aa436d80fd089211040528ce51ea2442c31a87610bee3d4c7a786651de9029600e86a902cd009e0118145003a1aa409686db01fa01bc2208409080e009c3038427221617dc2cc8f510aba11fc7a48479139200a635989c2804f008c0a2801d0d5204b407e806f089211043dd832d067e3d4435786f280470074354812d0db6181c885850501fa01bc22084070046121c2138f330bee1662011c01d025a03f42048407028a124c21389d30bee1acc4e6401d825a03f40378449088210242038145003a1ea421385f70be218d432a80270a0a124c0118f331eba121c4e7864713a9008e013806f025a007422487a901fa101c21385f10caa008c24395251e69009e037812d003a11243d480fd080e109c2f886550dce1024014802708fe15747a9865f1e75009e013812d01fa101c21385f7028a173c014832b09421d42014c027090201bc096801d08921ea407e8407014a109c2f88655088205142fb8635088e3d447ae8531015e07c2013c06f025a007422487a901fa101c21385f10caa11040a285f70c6a176429980231e663d447ae8f3f08be15742b0816308ca3d2474d8de310ce) (ReplayFast.packedGroup 6 0x11342d68ddc8b9b043c02445ad8b9e096422b889d10ce16b420186770c1e47dc28185cd1de9173e2f385ad84b216b42fb85ed00b2173a2f6c25908ae227443390eb0aa217b4229861707ce0aac87384b5029a48cc26f45f780d64b643a585ed19ee02ec8e7828f203d17b62a884571df235c4022936510ce219443490eb109e41c420985b50bda3c74a0a87c7289e11d422184451012195c72580af244917b69b2886f226e4c4a2d6cf4925b23d1a226c2570b5a11342c845dd855249ca226c2590bda113432f936510ce115c20194791ea511362f682590bee0964201936510ca177422691a31e9d177620191a31ea1113622b825926ca219c875855108060aac87385a3029a11342fc85dd270917e60b68e468bef17dc7ae8ffd0bf202ec6c845f98aa2115c2018ffd21ce168c05d936510ce05b42268d408bef3d4c8fe93648bdb17b432f8f4a8bdb09647a490e71de635f40b68e450aae3d148a08f168b5b095c2d685908bd750bca6845adab5616b22e9c0bb289d17369bd8e2a8b7f19dc77d45ad84b216b42e685be8b5b09642ab84570ba616b422985b108ca35c443780bb237e435402391371c96063c792815322dd177638992c68b5b115c2d68d711eba3d2405d91bf113a4c5c725886515723c722e9c259022e174c2ecc9451eb9174e02c84290b4614949b2886510d2213c83893a100c616d4a9d45cf9eae53b46b745cd88a63d5a2dfcf591e8e4d944339053097206dc72445b188a63d222d6cffd017614a62948d72889b43ac873814d23ee12e430584df0e261e3212bc257091216b41438de100d6378c12ac44f0c2e0f9c6218255251a11322d6c4890b2115c63358de48a0328f4280448984ae12242d682590ae2188ca298a6109a515c62b8825908ae3b5c2ab846510ca213c42f93750f0e35348988e248b5b15c412c806b0b5a155c2df8f4f23c616c22dfc06b0b7e478c2e6806b0b5116fe67382f91ea116b676c85ad1db515c62df82590b9e298422883a30ae2134a2e7c6771d8516fe03585be8b9b11442b88d708b7f16fc33f83a31df116fe2db855d07463d7a2dcc7e71fae04ca2dbc4bd217a11441c4861f030e2cac91645b188a235bc6fd9131031616aa110c0bb044116b665b82f88b53185c62182f88913095c244865f04b23b7453091390cee35722b8d2a928a237ea244c48904ad14a63358d50891314a42b8848924523d7422882b1031637ec6ad45718a523bac3358ecc8a5314a42b89229091244e42d445ab9dee3d3c78d91411c9116a66b982ad04b21cec228818702c647cc6a88d5f1a7250446b645758a8a45022b8d1390ae10f862748efd07c23bb22b8c5711ae6199c6ba457184b248a42ba802f1bee15c43358ef48aeb01ac0c384af0c56541451e8cfb0cd633222b8cf610cfe3bea257c4510711126e3bf91b484e319dca18425784e2095c14382711bc6095e25782590936095c33b8ec30ae212dc22b84030ae708443078de9057644ea2b8c571237e3bd22b8c457080602ec0238e2b02a612e4059818f22760aec8e4452f8ff6407a257c49b04ae3b6c7ab8ef904b2154422b806b264619fc7af913b05762274433886521d63f5c42f84af087a397a257ccf721aa063c05d8433008e00cc9cb8f51237e46343b28e4b230a054cab1449b8bce3d22244ca6104b1095e12c849b04ae12bc244450d8e42434a257c4af1a99134e33b8d50895f096422b92791fae115c20182110c1e474c93291f7096a0d248bc8d388913096424d8d7104af29842448256893f032c625838489134d94432884f26ea219c22b84030cee3b2c9bd92271c45095e530936510ca213c9d086d910d241c422b926310de44dc43387e721d615442018cc12436045c9ba8489090a000c0318ee904ae4dec2ba8e288937127c12c8a610936355224fc52f1dcd126e33b8d8c864b0e2c26a427184b2127c24d832504e110163aa85b50ca909c622b889d10de44dc432885f109e21b441188671fae43ac2a88dc11b8612646ef840502be44ac1ee81d9022a04641384499896e121c287840f0eaa16d459644059b9e101497a8d98880b115c44e8c7718f6370c43390eb10da1544311840302a612e48fb88090cfe137c23b84791bce1bec392876511862cb442e85b50ae61012138c18f18ee31ec6e190dd0576397c1678211087a18543098271053e137c26e92e10e3e11dc344432580d612bc1928cef084e1262257c2590a1a12d425785711d8512be22b889d10de44dc434907110ca213c43387e721d615442698fd31afa357c0af83dd09ba076423a811309421da42088d3900124bfa24dc49f1bba096403584af09360c960358d7d064912be25782588b4b0aec944459982a243dc0ec88410ff9165e704866b1b95127e292849f0b2337942c5c66b1b85127e12c849f08ae2274294858b1df61364a918e2b08a602ec98c458b9afa115c44e886f226e219c7eb8551264a3c7c7db92f88a53128c761449f84b214a424f857194c23542294cec3093f096422b849f113914967a5866b1de5143622983e6864b114c05d832b0649141ea26831b024e4f6a274c3dd27bd139601980bb008e3f2c89d44d598863f641ba44d38aa235349b2886510de213c89b93a10b6a35f4767815f25f2063c6be86170cae19541e782bb280e3894ac880fa895f185c6b58ef31daa)) (q (ReplayFast.packedGroup 6 0x37822b8cd3118fa00dc84e44db98e652fc697445f8a6e136a138c45f02ce15c41388e0c8ae3117c32f84ab82ce378a22fc6230d46103412c81670956117c2278571191e559c70284bd06ea05f451e90d08ae3117c20682590b2e188c35181670cd6199c63985708bef006494f445f82ce37942068259095617dc0b384570cd6199c22f8dc91dfa06ac937856110ce2194829884f096a4e522fcc61b0bf117de0b385f708bd165e31481671bc112ae20682590c52095c25586ad02ce165a356c28f27e512ae0b384ab1a6918a60b38628889303f459c42578892059c12b8dc28d5719f46e146a982ce34c2314c6630cfa3732224c25708923b0a12bc67d04ad112622482570cf2198c314867d006210348fc86a88c5318a412b46a99de63bf477d844f25361cec5668ef48d4b14dc83d469387aa42e2284c17d0a11112601884488c7f032402781108ae33bf42aac17d15ed128e3aa91ee888f3e0c31f8634856f155c12c425784ae059c6e18ec3088e0adc6a8444784ae059c6e18ec30062115c20686a902ce370c7618031088d095e3358571094648ec8d688670062095c22b840d0d26111c2aa867720f63d4c7b08f5d0aae12f412c817d215d1a4e2b884a30062095c22b8a211e951a1e39487b88947095c251457184ae059c2b845f78c86115c2a4846510ca100c7f4425782ce115c20682570bee3b0c77b80310d4a3bcc3498ef90d0e111c354d07b1dea155c86582588d4b3b0c0188a208d0f00c422b840d2412111c83d86731aae155c77e949104b117de12b816708ae1034352803101f217dc34384470cee41ec2ab825921963d3c3498f508d0f35bc34986770d0d17de12b86a501f200c422b86a9088e41ec2a485f721591aa622b8a211ad51a9612b81671db21a9434986a88d4b115c2068ed50a9211944338865235a213c42f86a50d52126476b90cb265a0962354c6771db51a9676a854908ae388234ac6171f65111e22b844684af059c20682571bc237046e186951bba1a4c33b8de28d2b059c22b854908ca2194434885f20e23f4c69890cb219e377c0c791e08d27188c35182548d1312048d946879db603e46b8468584de0b3498280848cdb0d2493246518cfe379a31fc747055d18ae70b911289ff05d426184510e8a13fc3159093220d16de1a68f1e89130d9c1ee83fd16f90a06068944683c710ac51b4167881a0a042db816704b212240c3845108ae155c2328865109e37ec9bd8d5126ea3bd20b3c2d50196130c0c38ff908a200e40f181eb01de13fc0b391068b6f1224715868709120a0422886510c7e19b42db87c71dda061c02c840d04b205442148ef5095e0d343424687aace19422dbc40d011616da341c45722d918fe244863f1df1194614091390ca116b62d68efc8ca312246a845b78cde095a2d6c55d0b6d122633b82810ca2443423d847d2ab2130c31f84510116103467b8ea50cfa12241ba91330b59194633b865100b218fc1408451081a19b412c86830f8e3c740c38e4b02a20d342ba8f51095e10a4342d4771615194633b82810c7e44e46b8463f8502061c87386851d8618fc3428ef70d0e35440228fe104f200bc22b86508d0f44e414046858502061c8738683881a022c336867d04ad19b675282808c7f0a040c3803921ce022c20685d5218a1222304c67f1ae9142639d95c115ed0a0614086490c7d0a0614085090cfa182422b8403081a114c87382ab21d205340b682591c56154444e84b910b1142614086290a120a0232ec4710afd194610892008a1335f422b840d0ca205e40b68259113a219443490710a1219f47768e2b01761972328c4531bf6499c22b840d017a096444e886920e2142633e8ec30fd63542140c281011610340dd90e90a123d5a324c67d1de518fe1408f468c5319bc312c67d1df118263378ef88c0b10049424077830a513c177807701e51766a4f91ea880b19fc7af4281811610342ea81bb080a397422982810d46176467b8290880b0a0435185d9011610342ea81bb02f200e422b907f017a43a47a492550866392c8018cf71ae23e2c25c84450d0a063c0d58f510a6e4e2c432884f10be4e8420285128bfb10fc192874d0b764742148d0c905224fca140c5e70072022c20685d5037605e463485d90cee115c20181790072332483f80bd2aaa183c715868523ee06ac43382808bf3131c1ba45f7a1963d122ecc5d90b7f197c2df45d98bb225147ae85d9811610342ea90e90375164612b81bb0b5a16422e7c3fd07c229c22d6d4bb120a19dc2ec444d8cd619fc7b041bb8bee09642e78257089a16b40dd8de089af4bd446484c9036a450a208c2a9276106ee22b889d050e378c60981bb06a6159c432884f0aa2115c03584110b6a103c2438dde88231d2c14792130c2e180c3008657165a412443184d7079e407c38d863500f2110c43d900b0382364c56541bb86a621bc89b8865109e219c7eb87e70aa206ec00580091b86373c97c92ff031e366465f9517119106ee147874b2426185c22b806b0822104c24085b50c02195c596810b03761d9431a856d2ab917de12b844d0b5a378412c85cf08ae227412b844d0b5a0a1c12b844d0b5a378c12b844d0b5a34c422682570b5a304c0618865109e09642e78551274216d4596842914fe17fc3d48d048bdb032c0c7820903aa0534a1f45cf84ae) (ReplayFast.packedGroup 6 0x119c35a86130c2a45ca393c2a905de46da391c4750e3f0574ab7471d9f8e35a2383c67b1e851a469de86908cbb133c2c0865c8d23562c26786910b5d1bee06680cb099d1be60c686d7819600aa314c7a5247d134e2698d9e89df38fc0e5c38b03961d321bcc37900023cfa272c53b228111262778f1486f3000436b86cb09ca115c14b8d7d1e2a114c1f390e90072185c206842b0c5228dc04c8ad70952032c26683791b6a0edca0380ab015e112432b437987fa0de47b5847e86f32df45c5837915ad1396272840d084d1b5e30b840d007a1b2c2298d7d1ffa0aac1f380bb056e10ac62186392482169c2cf8bf307161a9c085846b08da2ef2277c3e1290e39ea10cc219007a13bc65d824d07da036c06f85d88d5f00f407a95470bb117266da8c43007a13bc357822f05d600741f680db019a032406f85d90d4e46442e490168d5f09343578cb319151b2e0008dda8d5f09346598b8c8d4b2b742f18ae08c530a5c5ad845788ae35a2304c3b50ee606cc85c85e7803e050a269cd030fa5115ea2e8f0904f23b1a133d45d04cd0ade17f830b053253ba12bc3e7087e2f8a092c30f17764122035c2a91f0500060359209000204942698d70824b00040928257056e000429442b798be3174826827d9ade059e33e8d50824b00040358125241235aa092c06b024a059c000840d02ba058412c8d5f2ace18a20b3c609000201ac13e8d6a824b00040358257081a059c2f3845702ba05340ab8259007a31a4092802d0cee0adc08985492431115e0358167240e00042694167800201ac12b8167029a115c7a48d6b055200b47f8954288af0534351800100d6095c22b840d02ba055c12c8125005a1abc36586a51ea11abe035825708ae0aa49bb9542824b00f462f8d39033e032ca06939d023a04942038b5082cf000412b840d085218246b58d710a92059c154803d05de05ec58f8a0f040207f41d7874318291826903806a82cf0004035825702ce103412c80c318d635446b882a90d5e168c93986088d5f095c0008d71055210342158a44881703441ce42b782c2055c2054001856e095c000828f0d5e01ac20693f3198e00dc12c815d02b6053c7768ef319921b5c71542b784ae0adc000c6af00021bde3378ef68db30bbc0bd8c408daf011c6cd46af8cee00022e1d1910b864372000c6af000219ac77c46af8db2095c36b828f0b461044776806b081a1abc12b86d7056f0a3c0358457081a02448d6886708ca4fcc15b46638cc63bda37ac1611dd91abe0ad86ae8db319ac00046d780021b56331866b1ded1af6a6e90a08b5753043ec44db8d0a12aa0e6c17b15320bbc0919480800300042d581cd1eba33dc12b86a300d6115c20694bf04b2136caa58f1c89b71a8c2ce954919ee053c0dd8e4a839b16ac00086a304ae01ac22b840d051e136c0e68f1f2a961aba0e6c28f0b46167490981cc8b5716ac7ae8f4900d6095c22b840d0d791b2e0ae815704b2485472546bd99ee1a8ca5f87db04b116ae35185ab00011ace208862982c2055ca7d8f188b57095c147840d0b563d2c31486afa7e60962314c06b08ae1f6a2d5c2570b460a3c20692130b56095c147806b08ae18a43ed954b1e2d18a626d82568b5752fc12c44db8b461042000c62900021a8c12b840d0d5e3d6430b8cef089e52fc1f383a304b2130425f84c31e9e4bac2a284db0b551abe00086a304ae01ac206867d1df6185c664844f297e0f9c1d18259098212fc2618ef525d638ac2a293890d2a136c0a7819310de0f84a3146a98cfa30322c8c67d1eb10006206800104b21644209c4131eb1164635185910c533be4312c67d1ead164630b825709cf310ca5f4001800201ac22b87db1e8d12ae0df92f907ba45a2000c6250002104e33e8efa8003185c03584570cfa19e42ab8ef31dfa119491b88650002213c209908f0b6a474477a440b9c56503477643c38e8e2c3a138c44f275101ae314806b04e206fc2ea840d0b210d663338efd19860a1e23e918e80d701ac0b382868377291c9eb8359288901ae25586170376113c138825702ce0f0c6098635089e304c0df86950c2e136c1fe83e100d60f9c1d1840b0986139c35486af0a8a2c5a358c85f0f0d1abe35786171826136c0df81512a0631d482646af889e0f9c2618da318de4132354cc87209a380a1e1c1bb089e09c40df806b04ae059c33e867918e63bf41f392dd0d290eb63a3818905520bbc1d683af07860d92341c18f272d18fe227857189860f9a26dc2a929ed06ee2068271037e06ec0b386aa84e3059c6e186770c7e09c40b38de309b60114354857107461a0c33e8e028d53059c6f1844f0d46095c63983e7209a130425f8dcb25d619e434a8efc8ae3113c30b86a304ae16742d186350e5e1d0459444db84ae136c01b8167081a096413886a30c7e378c22786170ae216742d1828f242618d439787410d4e033423d817d21e515c60b38257081a096413886a3084e15c226dc16704ae103412c82710d46136c31f8de318a6413433e8d328c7f059c143816704e2095c3518de30c2e18a42d186a9008a1a0c31f8ddc8d5b4a0c39a83248c7f103402c842904e2096412b816708ae49bc4328c7d1bbe213c3a581ab259e498c2da84812092180c45c863f04a11aa613882570b46103412c86a9051e484ca5f462982ce186e6e185978cfa))) (q (q (ReplayFast.packedGroup 6 0x188c35184a3017e0992251c03127ee011c21980b50166320c73c8e2b1ef60aec0c781572996024c9f980351dda1f6498e817b1f8249d407740c7818e0252242d561097e113c30b9287072a3fb431a92410d9e0abc1f894e0818f370c4538596812b02543a88029018e0e8c796802904b23764777923b0fbe3f9487686230aa2057433e8e4119aa33449fe88090d6a11dc2a9802921ba4fa40c784a31e6d031e0148751012a09646ec877524761f7c7f287d910be00c431186a3008e1dec2ea82551c823cbc66a8cd11e5a053c25c84590a8a41849f68579090a031c35a85538576154a3bdd23b235a219c33e93891eed1dd66ec80311e06515c94e409580520254777867d1e61025630b8094890b437424280b48ea31dd431f957700521d440da90dd05761df445387811bc21dec91d47818cfa3bcc6e1815d0062023491b87e1086e519a3bec63f1e5a3764996877b84221f843e29539053d1d463ba863f0ef6229c3be8de11e9e1d447a3477d8c7e19f477a8ef30ea2370a3bdc63f0052376479787511e591dd6abb876984b2229c132475f89721c7a3add2b328511d460188459246d1d1601a86d68e6f132451683cf22b11a1634282ce838f071c550472f87ba501232ec61725621a4431a87290cba133c2368b328e572ccc18d471d9dfa19f47bf46d98cfa3b12365d4c11cad1ace0238c83060a040c14a8df488bf219c875845e876f05941db843c8bdf102418d45b590360344015457187ea1592297c73d15f1134e15493c489533f9c0f844678c660e2c81942f98c6e21cc90142cb808e00d42974095806a011c8678c43071a2bd49f9402985f200a496c94bb059501a601d8ffd16b20254034838c881b05646ce42f980023bc417c80291afa114c20684670002185c2b8837d21d212a476980011e2a16d41ee8d69008a00bc26945b580023a4a2b8c2f9005235f401c84530596185c2da857121d200a22dac16d26321f041f38c43099a132c7ca8e3f08fe3dac3648db50d4e0edc94480af280d15c617c8467005200046be8f151e76000474984e51c85103617c8029006a0b2c30b840d188602ec02391cf08664774297c38d0a5d103600082f90052114c72e84670ace3cec2068535090e02ec86a91a7152100a601486ca89b7185c1ba865d0e0a1c2431a85ef0ca910563cd8b1885f3113c2b880011de200047698617089e00a420a86cb0712000420683e7098235f478a82f906c609d42da8d111cb216a426d45b5881a000420a80290d96185c227838921d235f417c827507ce12fc2498187007224dc2d48297085e2e0226dc34d052e129217cc44f07ce13041b18f1518ca318c69e82f9069a0a5c22b84a588562dca20ac02900ba1b2a110c541228101760198181008e0e341104029882a0174014844f017e011c92a83e7219e432c05a84c1034a12941cc948b026e2cf43b98b2c894b01740148415094a10349e844a5808e022c12a8035071910560008e9300ba00a420a844f07ce130c00084870a8246747214415889e185c1c480011e750de68268254826f113c1f384c10d2a167c2d38b2881f30abc63c405d86f200046b480f900ba119c22780010c2e04dc20a8d470712360c31f92691a79105600081371a9e0174233840d082a10ac6a7844f081a185c1f3888b071212fc2608d3d1b06124c1d684871e2a0d8c1a68c0e882b318c632904c826f0174233844f0002185c20a8f3d22fe1f344279375026d10567698cdf0c46181c826413787123cea02ec0011ad204dc02e802d011e1f7483880450002367c7494137800248ec3ee9071026e35a202ec0011ad200b400084d10596136c0478ed30fba41c426882cb00ba0114206842924c2180a02ec5b50fbe3f943ee90710fb2213c0168045082a42c402e92cf0942121c252826f086a1acc26e45d78b46126615486d9004a325a21ec19f039100a600080291de10a469968e92835b06b488a4029859600d4023838d0c2e310c148808b08ce000401484db1d263b4c0ae932d051e1f843ec87df0822208c3e2884f10be43b478a854d09560b24a608e43019600ac107829f05420d2421b88c909323cea014c035008e0e3430b8c4305221754000821f247608443f087d90f8a217c749854d0bae390c065802b2376195c59682bb0eaa397c14f8437087a0d2446480291e75175e0ae854d0002336466e923b0fbe3f9487687d910be188c3c393fd10123cec23c84770aa60aec05c93e9031e43bc7a1455382ba48ec3ef90ed0fc21f147ed82110062397ca6586130c2a1f2c412888f117a164c3928227169e319a26dc5a31da5135621f84d489470f942a981d4890b063c05784a30a250cae05d832a88cf000479c43e398da487470a42cb85960de60008ef08597000479e862306f20b2c000871c85971034213862306f200042338f3927a600047698031042209dc91d87e11fb6088c40286171046175c3ef8fe521da1f6442787c519b2337404587071d2605742a684ab0596397c1678437087a0f8c2078f79263e12143e48a6688cf000479c862306f20e6420684270c2e310c01b909d008e022c00087071d260574996854d0fc21f643ef882321da3f9423384db1e290b2e74982bb05964374889818f23ae3cea233c15d19b233743bc86171886188c20683670bba2fcc3b287611e764bac9c293ed26f2) (ReplayFast.packedGroup 6 0x17479e829708ae05a413e83671c86055c25b8ef11ad2336466e82f9037e430c3f08fdb0062084411190c30fba41c43f08823053a42c4032818f032e06540218323115a20bc15d8845059e19ec92242f99c8635a47498193216909f60118e431de2185c78a867b1e8636d41a682af201e2d5a0b4c02300ba35a486187df21da1f844118f3d052e115c0b4827d0c2e008c018805d08ae35a477890c30fc23f6c8ff85851e7a18d439e870684fb3bc430b8f150cf609f47a18e931b6a0eda0b4c0531ad2430c3f087c508860be478a83170422401c0b482bb2a2a3ca218bc0c305fb10c451b42f99de2430c3ef90ed0fc2208c13e8db11d2509f629d84aa84cf1b6476c40238046188c351825504fa099a14ac67d1aa509f601186230d46095414a805d04f90a5601186230d46095414a861a855b185c621844f06ea0e3c9468694852b008c14a827905590a5622786230d46095430b84470b0a0a5413a8ef6855b0a542c286950d510a568089026812b0d2421e402380463b5404a802300523b4204ac023012a14dc25b82ad04cd025604a82679db219f476140958b823b0c76b8b2d0eca19fc76f402380ba008c6b582672a5a0252149c45920b6119204ac0950046192204ac05d012a099c0118f45297a0aec86187e110460a4c299829521350b2e24e8f0c852b00c43b28b2d175a170473295991e1a532c1678f2707ae1cf43dd429385263e7c14a90508047008c29b8459268a099a156c45900a6170459684230eaa120492184648047099c04a805d004635b4a5e82bb0a920b2a011c549012a099c02e802305270a54a5e4023812a099c149829500ba49244569051018607ac0ee819f052e008c736815715b50a4e133809500ba0a4c2a482ad297a0aec165c031011e1f843e28e5f086e41ea156c67d1aad0a4e2a48292853b055c25c90b48527099c2ea809500ba0a5c14942958576031e01880c6852700c414982bb018f0844861907b018e1f82149c279249222b4a5e80c303d607740cf8adb02ae19f471942679bba0a4c25b853708b21aac14a809500a60174311938b10ca217c16582670b820ab2133d38b10d241c4436882310ce3f5c40187e70a6e00bc6448c8d1b96099c14b92cd00c6002c004800d0082010c08d8503053a0aec309822323fe0a7c16786bb07660bf42c9429d896e014c456900725ce2d7c0c7829d1b450b2e29b84590a0a014c06188a3031e4e9c24084230b82099c14b856714710a4e2a4829505960254355829500ba0a4c17c85c11bbe374c3288dc285f3372c701829708622e0c33f85611c150a4e14982cb84ea370a149c05d0186228c2198053052628dc51c84310ace170428f8b2c85270174061829705260d042e08b2d0846149c6db856713fd0ab6596868908450a5602e8d30818f10dc757409580523cb406380950a92017414a80291dde48ec3f087c504ea00c483d90270cfe10dc0058f2f1e6e3a8c9f44095812a031a14ac0291acd031e0148dd8812b14dc22c934480bb00a404a80c70116114c195805d1bf64aa42bd83e7055a0b2c78a8ed3239e44ec16082bb21aa063c0bc814d011615ec05d8033008e0a5472883171ec5031e24282f908820e8c31f80c7114e02547218f3b1de23b4c79e814f032600c413b80930fc21f647ed8fc10cf645947a1800f1c261a5217cc0951da6121406384c105f206fc22088a7012a00c479c8e431e7a336466e829102ba0f8c25c82770fc21f643ef8f3b10463f6c876867b1e86153438f847927d23de42558477057647fc07d83510b0e4e049b743e38a0a00d401881bf02ba0f8c9f2853b0fc21f643ef91211fb63f0487684751c863cf48b3873304ee003c8d744c1812a3bc217cc485018e11044538095008e185c79c8ef11da63cf40ae803104ee024c3f087df10463f6c8768fe50cf63d0c6da80cb0e8a083c40282230b0a0b7c2608f3b036a4bd415782f8898314ec9f684ab08ea3c540b794dc890b02546ed40c7890a110404a8e9319b6031a242c0951da602542208ddb1d2600c49fb8047017e55dc8659255086602d479d8cdb1c863ce415d81572996024c78a87df02f63f947fb850688830254136c0291e55025604a8ec30882229c13640c78c7e4fdc02380c6888300a404a8ed0818f02fc92a90cf090a432204ac029018e025214ad3f7203e1acc3a48b11052a0d0c25192870a32087401580dd0eb9031e31186a3059602ec2299003255237ec86a913b0576063c156814d06561da4063867d1c923c6c2ab84970eb50b2e89d82c100ba02ec8e780330656114c02386171886407c16591dd09b5031e0638eef04cb229c77b40c788a60cac05d900322760b0486a83e7239e00cc31186a3008e175477793f7203e1acc14a83430676128c2208c0c812b031c13280950ea200c44538623098248ec8d688670cfa39246768ce9029e4e242ab8f4f07463d1c25c867f0e3e3de47ad847908ee154c9f444c1914e3bdc01884c1074619e477e93e905761e02260cef51c5647ec94d44a3945602ca242d56109821d241b2848484cb025445384a321960992251c0c7012a188c35184a30af248ec3f087c50cfa229c74c93f7114e011c05f90cf219202d47a382bb04220a7cab083490e9212122bcc0c7006254ac77a44a3818e02543a884a3247646b4433867d114e4e2c7a744a3914e)) (q (ReplayFast.packedGroup 6 0x8c6be802302ce114c894801b00a60b4200dc453225213242658b410035059e0118d7d004601b4326805d08ae0a5c874816704fa11241fe843116f9059e0b38023007209520b3c02308a644a402e8039040e4c640b687c080db008c31186a300da16a40b3802904ce008c6be816700ba00a40ca82951af506560f182790cfa008c22983e700da18fc186805d052e059c0148eed032a38b20f1c02308a60f9c036863f061a01740148167052e3c8c7298f05069a09d42524195869a12920b3c02300da0e8c31186a308a6185c89484bf02ce078c621839f0d29059e0118d7d02ce3b64011861700da4eb41d1867d032909ce0a88ad2832b3bb47658e2321d239d49c4929128dd059e0118d7d004601b402e81950c2e4eb41d181671aca363c69f8d590aea43a46a44195804635f40ca86a9032a008c22991290c2e01b49d6830d00ba0a5c1d1829f04ea09cc05e82fc84e70ff41658e8b1d8209cc1ef8b7085970f845b8867f1ce50a7e7768efd1c6a3c4422c854304220d3423288670fce3f5ca37829f1d020aec62b41958046114c894861700da4eb4186802f00ba0a5c1d186950b0a065413c867d1dda38ac77a91ff069a20045198fc1017a51bc73c419588a644a430b93ad061a0a5c1d18f1b1e9e065477b95931c9228cc2ba80bd1d3101b60118d7d00d9035e3a1863c80db01b401480d71da10a76387914481af188c3518023003601b476c86230d46035c13e86a88037114c894805300360b42036c0231afa01b20f1c6170b82515205bc45f271501b6011845307ce02dc1da830d098a10fc014829d0c461a8c02e861700da35e46a98c611ac234ec1a6815903c63e5471f85fd0e6a19fc6bf41e39aa60a5c6bd8277059501b6014829d1e5a0ca413a802900460a7431186a3016e3c4c22983e7098a10fc25a805d0c2e01b46218f951c7e1c4c191815f07ba15448b8406d852e10ac0f18b5b017a0264036815f15ad0ca6014829d1ddd0c5e33f8f2085972b4c519809916ad02de0148023053a02dc1658f13062e0c8e8748258862f3cbc2ba8e4085973c047768f0328ae38b429b846502b20d3443385b921d2064c03640b780520a7402e8d67053a008c83f806d08a60f9c26584cd0052188c35184b50c2e0b2c62180f91f2a3e0c71f87131e260c5c13a83dd016e3dbc9c4867f10da3dd44118735059e16949ea40b787ba057c2a884df10fa21fc4119137059e44ac15d818f016e02e404c85e6862f3c04781815f2712456c0f842cb853a008c83f806d08a60f9c266802900ba185c14b842b1e263bbc13a83dd09122d6c51b8b7d1b6a02645ba8acf15ae2da41b78b72853b0174011829d01ae114c89483b500a60b4414b942725864fdc262843f0c461a8c30b8d6b0776172c2e391bb0d4e09f41fe856d08624abc291849111460c6c16586ed01320bb41a383910bc218bc93d8d6e81f30f3c9aa914481af188c35180d701f10be630b8db5229d03e601184532252014c16893f700ba1a442188057255e29742c0846d0e920f0426788a30d1a025c8ed401b88a644a426584cd27ee185c82885c11f2a0b0c4398e3f165a451407c860908a644a407c86170c5e1cd400d420782da081a179c43108390a7601184532252035c029829d05a3170459684230e12148214ec023007243a406b84532252188c351805d0c2e0954a13843f201e09f41658b4705390b2e31c904327f10a7614b819507fa0b2c04c8a35053a28ca165c3fd15a62b5414ec6a91f5239ca13ec02308a644a402e86170eca2cb42e384d50e6a38fc36087b70a2e287a12ac05308a644a430b86910cba13ba103d3f700a6081c26584cd09921bec01c90e10afe46ecaa840d78c2e310c01184532252132c26686230d46017406b863927f23e54363820794aa4f520cad45d04f23bda06bc02308a644a431186a30c2e03e406b862f00361b2423f40a38d520b2a00dcc43099a1d349ea8db50b8e160c4268657004a006c0a180af0145035e01184532252185c62186230d46017471f827d01ad03e604c81411145035e52a93d50d9e1b348bd402380463b4c011826d0046376c0ca80f90b822cb482882bb0baa008c02e86230c82014c06b842306ce00c46b4808f0fc21f744118fdb20e23bc413a92cd00ca0b44167800b0082010c19488050446365c415882711421a043bc83db07ca2d143e18cab06ce00c46b4808f0fc21f744118fdb20e242c4031800b0226201411183231de20b3c1eb8d9702f620ac10388a10a361a043bc8564832b03e40ca80d78b82014c12a83a301ad09f630b8c430b42166c3188197a7aa44a20b4c169147d0656011805d1ad2065413a8ef0832b03e42e08b2d20a20f3c15780231e2a00c415d805d24761f843ec87dd10463f6c7e090711ad242c40058009100a088c2c282df0c6e042ca538a4f15ce05340b480c302ca3bc472186cb059e0da47c0416994820da452140f9804605a466d8cdf01f2113c02e83e7074612fc21892df255e074444d82f308fa311207cc02302d23cf4778867b01f23d0a0b4c0231bb6017414b802308ae3ce479e8169004601746b48ef121861f7483887e10f8a3f6c4118cd919ba00c431194bd05761c1c167867b042247fc72f8223053e163c6d98615063e0da41d9804100861f4478a88c50a5e1cf439280c3147505a60118f3b0046) (q (ReplayFast.packedGroup 6 0x1e0c53d435b886227f214fc2d1188653441ad80f882cf534443d86c92501040600d82cb00ba185c6218c9502ce040417a82eb01b603b40718055053e0634059934b06c10e3e00e863686c3185c621801b192a07dc7cc82f3003a4644247863709221a9c21887290a7e30d461584ad15690a7e17a94d1003a53f2080c01b0596185c621803d02020c8c1ef8361210a0a7c95043618c2e006c01e82cb00ba0404621832302ce0d8406e838f11450f7e181821703c609321edcf151dda0ede33e80a2871f006c30b8c4303ea07dc0298f9900560eec32987bd071e08a41db438f8776194c029834723220e3c21886c924f609b47ad43b78f7a0edc5ee8f4286c3006c01e805d02020b2c30b8c430646059c07a92a1003e02cc30b81e3067607dc7cc83610f7a0f6c6118f4287b707dc1dbc7bd03b90d8632983ba83bb1aa47ad867f1ded059e02e816703b90c462198f8a82cf006c165861718860bac06d803d1b0a059a0eec01b0596185c621810106460772165c30b0595077600d831103ba4c6c599829e83bb04040d581dc850b021c09641dd80ba0c4406e801b0202077c0f081dd02ca403c0a68617188632541b087992496014c1988637076e0a140b48f14850b1ef423a8284876f194c1ef846908450d8600d803d0c2e310c1268347042e059a18fc3171e290c4600d805d020200f407a80c9019a07749608495143d021e53c808706da0ddc52d420d8f7e1d847da41018186228c00d805d031a032c01e8d850186087c0a09129041a40148848101049210c40958633068a49ec52f8a8514e2326c54342cb85fe0a645cd429fa10a4a9c1b741678862059a142c6a90145083630b8c43003601740c680cb007a3614357813f0186014c58d81af0419017630b805d04fb0b44a1240df9baa573471d81571e4d028e7a7886b1e8d017605182d70036185c62180df297e017213cc3b71e29017600d80a305ae037c17586171886017401280c906364644a2385cb004d017600d80a305d60b5c30b8c4301be015401e8c95005600746c2827d045618dc02e871b06c246346c9888126960a7cae28af1186e553a129c31b0862015a06fc0a305ae006c17580df049f185c621801b049e032418d91910b96195a127c03d1b0a423413e40df8c2e028c16b801b05d6078c06180de83c71e641ed829881bf006c05182eb05ae185c6218c95043e188c32081e30192032c06f831b1b26284412985cb142e286435c85db0dc9078e17582d700aa00f4015822f00ba0cba051c24f0c2e0b4400d80a30832078a097ca09025e282a0f1c03d14de078a127c01b0c2e310c142827905961e640df80a31e2a00f464a862318d20c8ca808c4101e60edc00f8025019a0dbc807824f07c60c7c31986c907161a9a165c6171886006c01e9459049a0c8ca40428581de0a141459509230e0426026803d021103be01e9459049a009410b80ef287e448a13cc0a300360b2c8da8278859700f40f1d2a7049a5374218836f24f63cf2051c617003600f4051830105a2078c18881231882009412682cb00f6080c1f79489079247ba165c12301e6540402681bf0c2e4124311841d2636207c16583c101f218d43b784430cb24cd41e2826d1e420ab418f431186020c3c14c92a72171078e30b80a305a20c0418783110036078c20cc04d21710fa65048a0b143a28340bb86fd0a150f46168876f05290b461ea83d10cb1078e01e8299049a0094aad40a383c6006c31186a30c2e310c01e83232a023104079900f003e009406480cd049a511c1b783e3014622b41f48431083e107432982cb05a209b4206c2ad1e410b461688b0b160654c459343e985fa08367c482f281470dbc051820d177e0bca1f1cc4322020fdc85383db9f7e1bfa051c1bf0c461a8c30b8c43003632540f481eb015e47bc1ef87bf07b60c5c15680a30cfe2a6a156c3e3055a38021f1c16102aa39aa18bc7bf062e3bb21efc6c920390f6e3df80731e420c7e0bb8b0516022c1c1f48afe83c7006c31186a30c2e310c01e81e3236a09e4026944702130324084811f020e044213cc01b007a087c31180c304f2364c06580ef1b0a401213cca09142e283435d831f05ca20ac413888d1162165450c85cb210a286c3ce841883c7188c35186171886006c01e92a7049a009410b94dd103e03e40f193710d32052421887490839078e01e8d9307b6078c13c43db820e0c6c0f1d43f0186078a1dbcf9b081a37ca191cc3b06450ed640f83b382fe0bca1c7d3f502210dbe98d82f2865718b4194c38b20850c8e02b88b885fb1d942b087bc85a32c543ce8b2485971b249fa42ad82b236a214fc6a50bd2179459b42958caa105c298427d807a361413cc31b00aa042420e8049086109ce9fa841c81a7032c01e805d01a6207c07b426d98a2157c3c4878f184d099e95d92ef21fd096e61b8c4308ea207c07c94d1031e096c12ac25508b221ac232886f226e075474a42559d2e09540ea425b87ae2e9a12ad137212a3d12103c0cb007a55b407b41e38862283a0cad4d90739059e9e0806d80aa107202ec0cb05ea0bac9ea8c4b220e01541ce863680473e1412d401b80da09b401184530c2e44a400d83a3097e01742e08b2d20922d04156405d804635f401184532252185c00d93ad061a01b402e8457052e3c5472183bf21d2061c1398e928037) (ReplayFast.packedGroup 6 0xf407b84311882015c8028247004209ca039c48f0221019e00d806700e6185c069803d056e093c06d8961188601740ca801b00ce01cc30b80d3007a0adc12780db12c22e1c621805d192a038a06dc0db0031038e12380f500420ed2069c0d300ce006c08082eb01c603b400d805d0b4e1bcc1ad410180e6006c01e82b701a6185c621805d0b4e3254080862d032e106c0b4805d020218b4039801b007a0adc06980670b4e325430b842d064a0e2c37d801b192a01742d38617188618b40cb818d007a053421683250716072c78c83db25d611d423680f503b607cc19187671449040603980670c2e04745d3810102ca106a080c073023a2e9c06980670202063208ec07327f2006c01e82b701a6019c30b812d01be106c080c13f1145037e0a686171886006c02e81011a360f6c23a80df007a361407a81f3023a111a080c01b1e2a00f40a68617188601742d3887b031a0b4409e8d8511920f6c2b38475062e16cc35740d380a6019c02e801b01a6036c1ce40d38c2e006c03380c302ca106c039803d056e014c0f7805d02022e9c0694101803600f430b8c430b4e3254316842d064a0e2c37d83b301e9034e78a86170036019c0618073007a0adc13e81ef03ee034c95d824703c60d0c18b40d38036017430b80670186059420d8073007a0adc029814d1886325423a83b3055a0f6a039c0670c2e310c00d805d0b4e325431186310c0e065c0c6807303ea077c45140738c2e006c64a805d0b4e310c31186070c62065c20d862f048201cc04380730c2e006c64a805d0b4e310c31186070c62065c20d862f04823bb478a867d020101ce033801b192a01742d386171886188c3038631032e06343178243048208c411c81f703de014c7cc827d07ce095c01582c10df6032465e8709068e1eec3764019803250b2033c07300ce006c01e82b7025e034c175861712c20fe4621951e81bf033461692ea81a7006c02e812f0476019c01e82b701a601cc142905701be2814520836b14850a1602e801b025e08ec033803d056e034c03986170836037cae58a0b141a0db450e40df9e2a3bb406f84ec825f019c00d803d056e185c621805d192a04bc127824700420ed4a6e424f94de0cec0f1412f80360174033803d056e185c621812f0c5a093c1c592ea849f033407b814188d610b2097c06700e604bc22b812c825f019c039801b00ba00f415b80d30c2e087c311877908362b9c17240d38c2e310c2d38c9527aa034a039c61704fa006c0618c4300ba169c01e8c69049e0c8c1758c1480cf014c039801b00ba169c1428855047209043178c950c2e310c31886230c0e065c20d8067064244a426a8839016607b4097814116690a1603980670c2e006c64a805d0b4e310c31886230c0e065c20d862f04820a12190c3fd02ef364c0bb407380ce185c00d8c9500ba169c62186310c46181c0cb841b0c5e090c1208239043e1de4039832107de0c8c60a43218c46006c10f805d048218bc64a85a70c2e310c3188607032e106c0338779010e0b961f48f151dda037e33e80de80e7364c5048a1d1406282c19086b705ca0dc437e84ea80cf185c02e863107ce006c118824300a600ac2388c950b4e310c3118607032e095c26787090cb202bc32a8b3b04fa030c20d862f048208e412783230bb20dbc1a3820107ee04b41b9841700ce01cc0a0c14101bd019e100840d00cd0cde01b828b066e01fa1b0c3610f3a1e2c54e445794865354529417789da05dc776441988ea1062224cdb5179d111e3dd87bf0ece44f2220cef302c2370a1bbc61718861cd439493d501f253aa16ec64f15f507fe0cf8f290286132c38282dd03fe17da1b9c37718222fe41b98c02883f1e6c3d08c2488370f3c9aa900e835f185c2b388810eca02bc14a4149828e05240d794470bed0df61be8c490f3a30821bec7970f2a1e3c60f4377964e2c2c1b88b0282ef05dc57f8b0706da2c021aec41b15650bd65ef8ba506e22eba156c4c728c904be79082ad025d06ce0d990b8858f1b849f841b18e6e0df20a0c6a90e0e3bc2080c0871e35028e3438fb50f710176080861700ba013416890b880bb0404026801b00ba185c621803d192a028c16b82f505d6036c1c7884d028200f40c694e529a1059e01e8c430281028e00d803d0c2e310c08080a302832a94a5f40a3803600f4080804d00ba053430b8c43031a032c3a295571b0a099c23a80e502ce0d740a081b122521b0c80686f300fe092419f80af0c6606d444080a307c6082461b8ef106ee107c163836917e20b245bf42c798022dbc1638bea883f2dec5f7437786ee0dc41b68bff0bca2d9a1bbc41f06ee302c2f28b70883f2fdc5b282c717cd08261048c05182d0826104837706e23022104cbfb06da2ff20b3c18d2aae032c30b8c43192a207c07c816683630174080818d2aae185c621801b019600f46c2804d0e8a099c0728475029a0d74104807f0516511c1c08bd103621066051816907c5082602e818d028244a400d803d06ba063c08095570c2e310c0658d85009a1d1413380e508ea053405781af11920824a23834704920f5c31980a307c61064778841f059211042f18b7717220dc45b54441972e2de41b88b6c883f107c2f185e916c1107e5f48bed06e22fd220ccc3704a90f8e52b8f148147028c79e41018c2e09f4080436194ee))))) (q (q (q (ReplayFast.packedGroup 6 0x159a034c01b0b4e01a402e80570de600dc02690a50c5a0b1c15486170f7e034c11d823d074e409432c80c92321034e00d85a700d2017402b86f30c5a1efc01b804d214a0b1c154861701a60bbc08f92f1074e0c6c812935481a7006c02e82a90c2e09f4177940d2142034c95d40e3824622aa034c62d00ae013400d805d05520b9c1d780690ace07dca4540698036015c02e862d05520b9c1d3830106060c1401b804d214a0b1c034801b00ae0174173828b157e01b6093834680d31eec223870b281a0d9202bc06d00360174034843100ae038a0b2c617188618dc3a18a1481c70a64208406d8036017403485dd02d215b400d805d00d20c0c2699005093101a6034801b00ba08e400d816900d2017430b862d02ca310c071896104a6072c036425380ba05a41f883f30ad9038e30b8c43003601740b2862d088605a403480e3039601b4168876f0a61072e30b8c430036146c24581cb0cb24bac1e582ac81c718b4229801b00ba0aa417382530186038c9dd88a281c7006c02e82a905ce0c0c316825304e6040484280190862169c2d980e3255d09ce129856d02d1096e4fc8a51094e2922129c05d0c5a006c15482e702f60eba0b4c01b00ba0aa430b81690c72006c02e816900d208e60b282078036077e30b8c4304ad076e2628be0832f0cec269416980360174154816902ca01a485f8443192a185c31b87430e621a9c245852b05a2065c0f18410832f01a485f801b00ba05940b482a90c6e1d0c64a87310d4e122c0cb41cb8922094a0d7c8a51fea09220cbc2e724ae0bca0b4c45302d2030c00d805d055249420cac2e7046609142f74169803601740b28069217e110c0a0876f0ed64bac2458b330a56069c18d83f100ba006c034816502821dbc85f876b25d6122c59984430a56069c18d82e724d618b415494f082cf1e5420f4141888647d2036c43100d901a6034805c81af0aa4920406980d2035c0b381690e620504267402380463e4c75841698036017415480692481059e034912881af006c02e82a9192a185c89493f7099613340b293d525d6035a0b2c2a905b60bfc1858299214104f62a385391d4d04be2ad8ebb0a863aca082c1050f421052082cb310f3a2c5a06dc3b71e8501563b0876725d6015401580d108de1caa069d4a5074d01a602e80d302f6006c177803d0552325430b8c4300d21d0c398862d0822500492b86a705e611a414d872680d310c400d805d0552185c62182ef007a015c15b806912c2093c8508021083a036c95d833d020a0c6a06dc01b00ba0aa430b8637007a0adc034824f2142008420e85a727e901a602e80d302f6006c154863700ae0bbc1d380690f32421480280db003e03349b540db8036185c11e85670f7e40941ae865480d3017400d82a908a6034c0bd80690c6e030c06d90a10042107407181050945038e2d3803d08a64fd432240d381c6017400d82ef05521d0c3168c97004a034a071c61700ba006c17782a927c218dc1d785a7049e038a034d40d27ae10c480992ae80bb0174034801b1ffa559422982ab25ae490402682c722520e2c06f92eb046604f42368079083901a600d812f00ba01a4229801b27ee44a415586170c760e2c975814188da287a097c05d08a61fa400d410f97662e8c1b48baa81bf013416380371c3200ac17d912880cf01341638037010a1074116810f288d0176033805d01be006c026861712c2059c076c03707f244249ec405d81be019c00d805d05d6185c4b080bf07f1017606f8067009a0b1c00d803700ba169c64a861712c22f3c072814d20c607d41fc818d05fe0c0c85b833f0e8a032c08e93d5035e1abc118862d0f6e11d41e7876507b6096c7498f3b0a820bd2072c0371829037e02e801b00ce013406f8617006e08cc36b841b01ca18b4194801b00ba019c02680df0c2e0b1c16b803704661b5c20d80e50e524bac066802a81cb0bac12082d7058e185c9fc839d019a032497582ad0e2234243b6872a81bf017406f862d0652006c033804d01da185c64a805d0b4e04bc0a092f101ca063445f80df202a18b44438123029a0bf439481650df644a20b2c037083203d206fc12f00ce013407686170036325402e85a702824bc4072803724824fe4852841b174e037c09640e5809a0b1c01b874501963864116829f00fe03941334141806e08e411888bf0df104be09780bf00cd04f601b80cd028203d2097c01b00ce04bc97880ed029a0134163803700ba169c64a8617031a1d1408e839904fa099c316847527ea207c26b80f9174e0f6a097c0ed00ce013400d803700ba08c436b80bf031903b600d805d00ce013401b85a701da04bc55f8c15024615b409e832b0036185c9fc820708362b9c18f413d8c2e08e4118862f0dae106c0bb412f8036188c09e92f1176204bc16c86a3027f2b9c78a412f8036042402682c70c2e04ba09ec04d058e006c01b85a7046218c460a807908764abc1cc8257078103b600d8067006e01742d38c9501da30542d98123020218bc316811d1b262812080c7bf062a1ee2076c01b00ba019c084804d058e00dc2d38c950c2e188c07692f117620404316811d08362b9c78a86a3025f09f418d411d809a0b1c70c819682030b1c92090a506361d9c37987b881db006c01b85a70c5e30542d9812300f21efc3dc88810ca610ea071c01901a7) (ReplayFast.packedGroup 6 0x5c0254129806e0a2c11685b5288d049e012812900df109c00d8069006e036c31b8c79008e0214080801b0b4e16ca034c02501b618dc06b8617005210ac79880690f56093c88e4069825e00a401280db0c6e185c00d8f310856310c92080d70ec24bac22980690476049c061806f14f9049e0978029004a036c31b861700363cc42158c4301ae1d84975806f0f7e012c5c4826b0ca64b9a037c617188618dc00d802500d2091419c8127019a195c07e806e80d3009401483cf00d104be012842b2482114c09480c3148904a606d8b1d0035049e3298a83024302b42059190823b0ce4066881b0739040e02380b3190600dc1828319020610241148df481b700a401280da821b22942138ff5158231fa084c61709cd039e6e286f51e0103966ec81611e59038e2fb8c4081b7015c798867b01b5037e213803724fa0214199875881b73bfc3548f0481af185c5f940d39ece153c7b84083818607dc1b9807a81032cbc03ec1dd1ecd01ee1f18f2280eb006c30b86db004a195459d86590ba24214161821880e7185c31b865516760aa42e8869b01f101a61d38ba71e25015e38e8f6c804b006c311802500ae181c2e08b2d0e02185c8248c430b46325403483a10eca09443008fc30d7e4a9c52686a680d3185c2e09049165a310c2d19051192a48fc31488630f4e529c106828d04a2123c5ae40578c46181c01286170036168c2e08b2d2092310c64a805707421d943b582510c023f0c2fb92a70846122c03490b280af009430b801b0b464b1c2e08b2d2092310c64a80570ec2019a034c03d1b09019e2e080530e96108c68483310c021bac373831b091e1a9a02bc5c120921dcc34e868d0b82014c2118ba91a120c141988c54804b006c02b83990049017629e8ef480af006c02e82cb004b0174012861700ae113c03387410c69019e00d8025192a0744ab0405d8036169c0128c950c46015c02e860703a10176ab0802480af185c62140258036185c02e82a900ae00942ee806900e606bc03381970101019e00d85dd0ada00dc1549401009a0b1c64a807b0ede019c03a86a709164c8203ac2a905e21d0c1d383cd00e901ee03d801b01a60a2c01b82a928020ec402682c70636124420e807d04b501ee00d80d3051600dc154940107620134163808300f60c6c248841c81a7104400d407380d2006c02e80250bba0aa42b480231496185c00d805d004a01cc06981970bba01a402b83b90822035c1e390da81a7439c1cd878c80e701cc041c61704f901ce041801b00ba00942ee80690ad2015c01b82a9280201341638c9501a6511c06b80df083a01f431b87430e624ee435380d100e61024115887308e611d461180e51dfa053406d40df809a043405940d7803600dc1549401009a0b1ca238c9500f61074247816481a7006c02e80250821020e00d805d055200942ee81ae80d3006c02b805d004a0732033c6170e620d5c1564055a5722ab2012c057004a015400d839903bd015602a801b00ae009402e82a91a1e185c0338069051602064b083fe80d3019c30b896100d1008e011812f027a3a347544069803601741548057006e53bc0128d0f0b4e019c42a80550ad201341638c2f07fe0cf4894806925d601b6236846b0eb901a634e881f173d019e02e802500ae019c00d822d00d2035c00d40678036017415480251a1e015c30b8abf04fa006c01b806d055253bc02682c70c2e019c39893b925d62cec18d80d107ce0e7423592ee80cf019c00d406d85ce01b2034c73101bd019e01b8c950b4e047417782a9074e0d94387912880ab006c02e82a9004a015c30b863b0e62015411680de80ab017400d80e300ad009600d85a700ae0134163803700ba185c221862d214a009402a8081110215b43b28b3b00d21bcc08089610fe2019c8c682948103169c02682c7006e0aa464a86170a5e2afc069808312c2039c10081ed010201fc14a823d288e1dac1af4083809a0b1c01b8083047608f41d383af03e607840fb8081052a0f4414090188107013416380370212020c03f83d103ce3dec14a851b1665042602682c7006e07dc0fe81eb075e0eac0428295073a40641e8851b01a21caa069c28b05ce0fc4094834680ab015c012862d0036169c02e861700aa01a437980d312c242641ff40d3803600dc02690a50c5a110c16382a90c2e034c084823b047a0e9c06680c925d60d5ca234109809a0b1c01b808300fe0f449df84912579034e221801b0c2e08fc3b592eb09162ccc8c6852a80d3006c02e8057006e0134852862d058e0aa4181830126560b9c03483f301a63bf47ad867d1e85034e069867b0ddd034e77886791ded01a61d383af04ce05bca524055806e01348528443058e14bc0d68141157e1dac975848b166614ac7bd8195034e511c18d83f1068d009602e8069004a15c42b340258036169c06980570de6185c034896107ae00dc02690a50c5a110c163812107fe1edc02a8761004a085c11992eb0636123c2398475021201240a6818f024e30dc74985411e75049e12a8e931e723cec4038f7c8243006c02e80570c2e01a44b08037009a429416382a907ea14fc07388ab00ce01ec52540e78242039c9788f7a81a701a400d805700ba0aa4145932b05ce0cfc1f983f1067a15a4a6d92bb029a11d440f899117ba036c77e4069803601740348565163a)) (q (ReplayFast.packedGroup 6 0x8406d8617188600640258db500d2109c798812f178501a602586230052009415f801701b61cd44fd40218096185c53786230052009415f80db03c60cd400b873d00360064013872901f201a4215802105fa030c517807a80430094215804b0c2e29bc3118029057e036c0f18341066a005c39e801b0032009c39480f900d21cec0108633046e0f9c798842b0e06342cac5842b2a265404061406994de1e643d18343210a3efc12e865a8097006402580690036036c30b86230052009415f80170e521cd47988037171a32cc2e4824a80d300a40128019009610ac03a404b8032188c0148025057e005c06d801b0c2e1b6c3d18db51676195410c85d08033185c01280db0c4600a415f80170c5e006c394873d009608ec6da8c43109a00642158020809700942138029004a188c15f801701b6006c798803d0e52012c01480250c460afc00b80db00361cf4798872919ae4bac034862f00e60c3c5dd8b5b0bbe2f12039c62f0c460afc08e884d004101a630b802501b6006c3118029057e005c01e872908563cc402587a317e5012e5f2804b17124bac06680fc807f185c4b08c43297e00fa02bd23f07aa0f4c86e402788a651a2010c10f00f5006609492ea802f009400d8617002e00640108765188625845f98b3b0caa4a0c2ee85d1225e46d410c40218c2e009c31a801b004e008400c8017008e432c12b941d060e0ffa013c0210032005c00d8027008e432ca0e803f87fa065c1ff40278036008400c8017004a035c31886dd0ede1dac975812921960ffc19e80de8043185c01086350042081c00b4021807e00942178019157a00a40108026807f114c012842f00322af4014803f00ae030c543878f150900fe00d8017004a035c3b586dd25d60064010876f088610bc55e8029007e0c0c025807c807f06aca8f8b51040244fc8c840218c2e093a00cc017004a006c30b80190eca1eec3dc8bf3167619542ae934b0ba21a3cac485b313f64a8200cc01b0c2e008400c8017188618dc023941d070200940108019084e006c0128029021a009e93d807c8043009421380170032011ca0e83a32196006c2d3859f006e0094014861718862fcc26a876b00ae18c49758129010a008410b92f105820fac0134021957e15b402580d306f90066012842f0031007e12c8ea08033006c30b80190f1a005c01280290c6a18dc22182a9004201f400f826f14de1e6411a81e3046e0f7c1a187030ba21a8434d914500e6194ca54803f010201a4354820902ce3db2040cd61204e3742039c1ab2939007e0148025003601f430b878d004249ec45292a7242200a4012801b0c2e1e3431b8021035618d422192a70172007c3298080803f006c15486170f1a009401491f500e6020a00cc01b0b4e167c00b80250052185c62184d517e604940ed84530c621dac97580210356006411d81c30cae021c908801f1f420d940988ba70259021e05680cd0479008602b80c314e21e5c54340198c2e006c2cf80170b4e13543188c43004a2fcc3b592eb03b6049401481ab00320084175951e8043009430b81251886006c175812116a1006600c8fa106ca04c45d3807a802f0094213813d01b6185c00d8017010e25846218021006e049c1458229288e206c064802a824f006c154812716ea442463f413d804a109c09e41378bee1b4c09b413d8036008406d80170c2e36d40238c430702008406d808700361a5408481010042011c00d8037010a005c09e822f07d904f60108047003600dc042933701b6185c0438c431b6a093410b8266826f32ec8ca412f8516206c1c040878036008401b801701b6009430b859f0b4e08c43188047026e0f9c0158c43010e2fca093c0250052049c5f28d06824f0fdc1f7801b006e009430b881b24fa11249f740878e124f5423884ce8043006c00b82a90556036c01280290c2e00845378235049e078c03d83430f721efc1e7806980d2030c0434069804a10ac1b981f7010d008600d8025002e0aa415580db0052185c010806912c210ac03d8127018644245ba8a87254e297c07180b306e22e5453241278c2e2584621928307ee0c440fa81e916a202b48c8806f833a403c1b980c9071d01a6010801b004a005c06d80290c2e167c2d382430c6210ac09b83e718862fcc798870927aa133c23887ab171203f402540218036009400b82ab00520084215806f018601a2037c029004a036c00b8021085601bc9a58075a4f63cc2037c029004a006c154861700f636d4953806f0166067c807808680df006c012842b05520aac014806f0f721efc1e7808280df006c9538029004a0aa403d842b0d2a01d41e787a904120dcc7cc8653165e3d9c7b885371eed01a65408a71146e17941668f048043009400d842b002e18c4121823101b6252c014861717e61d8497583e708e20084798857f0f52014402540218036036c4a580250c2e2fcc3b092eb002e090c120823108d611c42bf804f00a2111c07a401781b6009400d861718f218dc92093f908a6035c62181250ec24bac03480370252005c03794bf07f20c0c1998bbb0032091c32b8021159e03b4057887b287d01be00d80db0c6e185c6218025024a035c3b092eb00d204a4037801b0c2e310ca5f8068802f006c06d86370c2e310c012812501ae1d849758069025200a409387ab07e6109c01b927d1e62) (q (ReplayFast.packedGroup 6 0x310c04180c3015e08fc147887b0f5e1fcc1bb80791b262bac0e38ac4804700a401280170036168c2ce8623057e006400e802125b217743b28b2d0c2e444c02b8c4301061d2c94182f90046442436887b52b3e46d495387f3085203b4057853120ba1aba011c7650e9646043dc831b0be617c48ee8b9d018600dc93e40218eca185c2b081ab225e28b4356401d8032005c012862300520afc30b8c430106006c2ce92d9003a008400f83fd07c215b4011804b031a364c01f8b170aae3db2025c1b5036100fe30b818d1b262bac08286330d7e1352011c01d002e006c012862300520afc01083fd0c2e006402b8c4301061d2c96c802323ba0c6c128803f008e417c19b900f031a05da01fc01f0852173a011c617002e006c2d18635004a188c01482bf1886020c010856d003a007c1f083fd25b2006402b874b018608fc1478023294e1fcc13f8079292d008e147823f00ae310c3a5859d1f86008c03c83450c063ee413f4023847e0f3c147844318fe17c432b80af0e6e21ec6c981c1158d008600b801b004a188c01482bf0c2e006402b859d1886432c010803f0c66135435f842900461fca01fc0210032185c00b8057003600943118029057e310c01f802380460324128403f804a006c00b86170032432c2d18635088610a43f986031f864a9ca5492110ca647d40fe81f701c5008600c90cb002e006c0128029003a185c02b85a3258e008421487f3178e0a341fd8bb30f3a3cda00ec617002e006402b80250c4600a415f8c430106006c3a5859d0b4601ac1548165003a00fc221804a80af0b0c5ea404b83721234196403f8b460c6c12884d2803b006c00b806b0886168c2ce80250c4600a415f82a902ca0dec00c861718861d2c86581ab085200843f985ff051a00743b7865304fd00768f785310586123459e4019802e00943118029057e185c621801b0b3a168c00c8961003a177401f87350e521ecc3d886a700960fe4884833b06660924319806d07cd012e012862300520afc00e803f0e52005c30b8c430036167439a86a7003225843a583f7214e547c846804f01a207d40fd811108d2176201fc017003600943118029057e4b642d1801d0bba185c00c896107ae310c041874b258e4a0c01f83f9003e1b448da8b75067e4a9c2b382f9079e1d84a5380b50172030c0de80370292052c09b814d08ea012c3fb85ed186e15047b2404ba35a43ac0488ded1c3637aa01fc617002e006c2d1801d250600943118029057e177400c896118861d2c03e83f7214e547c846804f03ea080405c819d201e00fc83b8653085217fa01fc04f002e006c2d19283004a188c01482bf0bba167430b8c430f6e1c442148f130dce0dcc35380d1071d007600b86170032258400d80250c4600a415f85a3007e00741fd833b067e021a00ec0250c4600a415f80170036168c00c861712c2310c0cb83ff2a3e07ec2eb4019802e00943118029057e185c621808300364b6400e87130b4600642ee804a8047094402783308033007400b80250c4600a415f86171886020c00d874b25b2168c00c8037051e01f4011801f0ad2015c8f782c306a60f845da863308ce0e2c1268f6b04cd006600e80170036185c012862300520afc621808325b2168c00c806f20963cdc05680570e0248fc1e790330d26495c31983e7087a133a056c0250052005c31182bf0c2e310c041801d0036167496c85a323de0d8461182c3018602bc0fb884d015a18cc1f3838b099e07fc0a180cf04a102b600d801d002e47bc161884d06c24b64012862300520afc06186171886020c61181f7015e168c43982dd028e039c33f827880df005c00d8617004a188c01482bf1886020c15484290a7e15945e04019803a005c00c8617004a188c01482bf1886020c35f85f100de042c3a6838b1e6e18cc5e5878b176501be00b801d0036168c1548020803b006c00b859d0c2e00943118029057e310c041874b25b2168c963863506f6110c0568db500de011c084828f0202159c37586e70f76533c18d876102061a9c068801d023e31fc2f88657015e21ec077406f802e02b400d837b004a00a406687bf08523c4c3f9828d00dd033600b8617015a36d400d92c706f61674012862300520afc621874b25b2168c37586e708523c4c18d804f00de1eeca6787610d4e034400e8331145e0dcc30180c30ca63e62037c0250c4600a415f80170c2e310c0568db500361d2c18d804f0b4618d4221837b0106159ca8f81f700dd02b600d801706f6033430b80250c4600a415f8c43010602b402381090046007c2b483e10d261dcc34e868d103e3cdc2498c1b183a0df4378834509422ac2056c0170c2e00943118029057e310c0418f37085202b2066c025005203341368f36819b005c59685f10c2e00943118029057e310c0418f37015b14fc2b28c18810f10a43f94085a8ee106a041c5a906f101c603881ba80d7168c03540818dc205fa03ec399297d01ee30f82ac80eb11442d84073ab82449a034c03d0c89012e7958f2d1bb23c4c79780e509520242010cfc31f9a0a3412440198c2e0bda00bc0db0c4600a401282bf002e00643d3873d0036185c6da8c4317e619546598021006e52fc56483f88043009406d862300520afc00b80190f4e185c59d86550ba2006c5f98c431b6a093c10c40198036188c0148025057e) (ReplayFast.packedGroup 6 0x340088f5f00963cfc78e80651d3600742ba8e4a803b3cfc0008f33009619ac02f801d1eb90196268807521f1012e79f804b1d3615146f180011e661164335867d1eba3d5c453955f1ae1012e025873f1e7e00047998cf71a2a158c0c183f50f760194026866b00ce3d72032d2970306158c39f8f3f00023ccc68a84c3033a06847c4866b0cfa3d747ab8b3300e5012e79f8de31e3a012c74d815b2a4e0242025cf1d1e7e378c4458e4b02aa19ac7ae8085056a0d340be8ae8802319dc008401d898611440ba941703660e146849472802301540068011003a012c7a18d691d2601949948ed301a600bc13a80712b5637dc08b8f2b00fa0aec0318813287101f602985c1115a108c32d83d5286501c69948ed3005e1cfc0c58451282e53249cf8df71e5656ac2e08423177e1d4a032ce931e2a058c1108e4280970034752801d8cee004400680551e8635a46ed90c30fbe43b40258e93003a4584721401d802201540068f430096030c6b48ddb21861f8400e80650e7e01f4ad48cdf0ce23cf42ce807080fb3b4c15993470b0a4ad2032c0c31d26376c78a815b056a05c4502404b9ad2376c86187d919b6337c025888b1c860194307943d1e5656a4033c73f0ac60fd43dd81830ece1d841b280cd17720ea42ce824100cd019672184bb1ad2376c86187d91f821f843e28f1502aa0efc96a404b8ac635a46ed90c30fc21f14445804b0306021a025ced3077e538a014d3f719ad004633b800d1e86336c014806500221144025401180ca00dc02a800d1e8600a474980471bb601f40608f4108c2183405b8e43029e49b43ec8fc100224f9a060cddb1d26183c3388f3d114e3cac201845d0182390c25d908724d9030601b8047016f337c04fc0cb197601c203ed5a91bb63a4c78a815b01221f647e087e10f8a0f7401b8cdb19be0ad4307946f1c8619c479e828f02e228145758ad10da20b242e182a10666083c1234065801a514c0328ed31bb601540068f43005248ec3ec87e10f8a3a4c0238f2b0d62390c8be94230e8900a666f802900fa56a2014c029017e158c1fa8834805306046ed8ed300623c5444580291c85021e39f83f50f7601361598fbd0755010e075948c80831504a1d403b851e2962006c055009a3d2479f8459010e35c40008f3300a6003474d862500823b6c021803b24de045c434886f20e244dc031866b059a3d743f185c1029a057c2118f1d05de02d2021ce9b1e7e35c422c92211bc5010674d8f3f1ae21164067400d9e7e35c40008f3308b249bc4338865235a003476d804120fe02f4725924925f60aec78e8159298101068618de2801b1164937886920e2219442f886710061f9c8d680011e6614dc25b8cf119ea09d4966923b005e018c0058009001a01040218de30236140c83f80bd1c96228c0c793a7052604ec2508483077a089423180b6810f3cfc03cc0011e66017e33e8f57114e4c8a02dc0870625013633b805f00aa013479c805b013e183c06080d32b52014c6b48e931e7200ec08b80791e2a061417780b0818335a46508f2a813f41fc05e8e4325f63c540ac82e3013e492445182bb031e125a02dc04d1ad23ce402f80551da6034c13a80c11d26183c108805b1e5656a4029853b0baa00bc25b85c10846120408b80630f9e1f4c875880310e21434111821b0965016e6b48e9304ea00bc25b840308ba0114a0d937910b6005478a87cd1002031402d822302260b7c5aa40c184ea00bc05e860f04224764795924900a60aec72f881701c2088c16f803902f2035a058c5c1016a108a026c05f00aa3ce425b804d01623a4c2e98f1525a621d442f86712b563cf445390d50d063caa058ccdf00fa569a026c04d01a602c402b8f2a81633ce4749840308ba121c3078fb720dd013606080b1009a534c06940b19da63ce4795845d080612dc2b940878f7e0f243db405f8cee02c402f80551e72376c79580db010e0a4206dc45d096e036c76980872475036e2018cdf00fa3d04306947f10661f643e28a268163017c02a8ddb1e7235a40588f2a80bf19dc02f806581a6229cad3405f80aa036c06f80d31bb63ce46b48ed3003a023c25b87e10fba1f7c7ed907110c23f9429a81cf1e2a05ecad4827500a617542e084230902019402f81130016088c16f821b096203ca06dc05501b6037e06188a31bb63ce46b48e93031e0a440ae943481b7034c02a80531bb63ce400e808f096e1f7c7f28535039e3c5401e82ef02f6035e05a84230b8256a2069c6711e79034657990c2819f09d4986926e819b1efc3dd934b0ec229a205acd0927c603da058c087218502be0b092ed039d02b63bf8b86810f183c27e4083874a04fa03cc3dd206901be25b871e80db4dcc861406b84ee48e202bc033084a02ec44f40559dea3d4433b8f3a8097435495480bb239e44c408181bc807f4fdc686402982aa0d34a65809305761f843ec80b10f8a3f040c781328047008c3348ef10cce008a012c0011ddd008e00b8f410cfe008600b8efa803f2aac02a401d805a35a200dc29d06e9005e31186170036009400b80290b464b642ce82bf1886020c00c8057003a1d942ee80210046213439a83250c6600fc11f87b3003d00fe58d832e803f008c00d80170b3a185c012862300520afc00c801d0e6a0c94319844300ae168c2ee884d0042007c96c87652226)))) (q (q (ReplayFast.packedGroup 6 0x21a46be937b113a2d1c0568f1e80bf0024351805f1bc63b6c91d82750fc21f748d687c520e2219c9928f5d0b82458c94d8e9b1ea2374c202405f8012005c02f866b25ca3794038955e80bf005c9fb805f001252f415d866b013237940638edc81331524292400d8cfe0032040c73b27ee113c25791f3198618640408637019a1b342d7408180a64fdc04c809d249249c464191dd01ba0c0c1c3405f80ba030c02f405d8512017442b405f897a113c1ba861927ee228c02994af050e017c211405d897a113c1ba86190bf2005ca5e848b07a6425c3b89149058a330c13486c3010218041dd40258c1e02d2004cd5100ba005c77c80c100ba005c77c80091de6009466386730b5901760048ef3004a0174ad594bb1df1017676195ab1df200bc0048ef3004a11446648cc700ba3bd48748e79016e38ac261837502ea13fc2b5873b0a0102de25d80b709b1017677d80091de600946648cc706b212ba012c025002e3be46e180091de6430c8d688670ce64a6c77e8ef521ae52440c781b51cf20a0c06840259df6198c06a80d31df2002477985a3004a0f0c776402599920024779802501a63be42278efb08b6370c0168cc7218641ec3ec86670a6601742ab8efd297a39e439d8af705764eac0a694c11c5503567618efb08b6370c0168025218641ec3f0805d0f8a455ca5e40d38cbe3bea043c0872a41034608b85572ad1033e08b8557031e06d481b8e4c819b014ca41839e816f15140c98151016d02be2b18508810f3f14a9a405f897a122c28e83950e8213e2026c1a328150076370801c80133544012804d0012005c77c80531992331c2a4805f2586509c73c937b1c56021c2e083a10846120424580af08ca19cc21b8efd0eca196c32a91910c3e1874899935705da02d4776818507e6526205ac153097202d2057c1530972045c268886710d221bc8758861226e466426f84b30fc63bf438986e307ae0402043c009002e1bdc77c405f8012005c0608ef8809b370c0168009002e3be42a48087015e10d421b84591dda3bd497a94bd1c560aec0ab8c6d1ef219cc3f087dd0e263bf43e290710542002c6cf804d1cf1002677d845b0a92021c0668e79022e2274433886910de43ac3f38fd720e244dc02f937b1c5612e40a988090fc6074c26f8475031e22b415d800902720db47768d7d282a3be4a1c8ec28013000c004922280bf3bec22d8087019a39e444e886f226e15246638ef5096e55ec715805f031e4574149815f0eae3bb46be800680bf00e445694070796017a066c053198e02f49619249190600e402f40878a92014c2688cc71b8648849378e7910ce46b44608ce1088238ac7769007087a0aec04380c71d85017e8e2805327ee0b141818269019901361fa856102f61eec3b183d300be0132066c4231a12101a060c673000d02fe0ab84b90c220d3421c903a80374514386801a816f045c0e987f70ff21f9c83891e9026902d605a850c815f02bc21a907a816b0d348f340b1a5363d4a056d50b1c99021e01e93d7019650341aa8d850d1622e203bc2ef030a01dc35e407f808e126c056807e80fb1de40034075808e114c05d91cd227637ec16291492342098c06a40738f8a2c82038c53d1ea501960008f2c80330194011801880cb01c477c80650ce60062038c0650cfe0062032cef11e7e19d400cd0cb0031017e1fa921505de29a2024c53d090e190c0394019800e006431180490d46017c032819900e23bf402e8cc91dea3bec7778643090e01cc2aa8ef280e7100c25b850310a2220c20786470a1d01c600380190c460124351805f00ca0004033c66b1e69019602380bf084a4fdc0d4405f800e006402f806500ce3bf2032c0070092006402a405f8092001c00c806500be3bf2032c01900be326202ac66b0b210126778800700aa019402380bf006a048c9e991a102fa0a941c684250bf6124c9078d1f15ea080c024877f0ff5019602a80711a22344c05f812323422bd4032407180aa001c00c8f391e8212dc2308047017e048c9e98f25084a3b4c79584032925019602380b280ab0194003801900aa019e2b1873b2b82011c05f803502464f4c8d0817d106a0e3421390af241e08141f783f70e924bdc5ae4065800e015400c805f808e02fc01a812327a646841c6842727ee49244518c8304ba0694ab990a70eee4ba407980b52b12231c2114055803231c2008c5112616220a003c007001a3be2003c055001a004403380071dfa3bc473c853d08b201946638ef300a644e46a8811708ca2194437885f226e017c71581930a2251d48af81d709021d540a883d7255e108c77684310be21cfc3dc405f80a6114466484c306ea130c2288039221a45f436b847b08fa44d4310400780ce003402a80651de2116473c84b700be354493788651176001cabc405f80be3bc2033c055001a0044778806500ce3a94779406788b212dc29b80bd2492228c15d818f02f240040338eed25f63b0c37b9439103221dc2898755215256aa033d07f05c638aa032c0251de1017e33782651209012e0008dc48023003402a80111de2370c0688d50803b1b7c21040119de20004777866f1dee229cad5400d80aa00340088f5f1e7e012c00e932903163b6c7528e9b00023ccc01c821100f235c4017827500a6045c33e80631eae19ac3e78f5d100646bc058401d80aa) (ReplayFast.packedGroup 6 0x48e06b80b500a6184490287e1010e1f149928e5f00c60aec8034013805a118425b908b011e004c7d74121802e02fa08fc07901ae1c8406f883f05c504761ee872106fd034606b874f07fa0344863411ba8ee0c341ba41118cea02c2087c6710159034638c872101a10436056858d0075042e0598487016d04260c780e6800f19d4003410589860dd2081c2a929b504062c694e881ff40e404840fd82ba0f7499687e10fbe208c876868481f356ac05f40f7813e035a072c0e500f103be00c80cc80ff0e5c03f40ed802e01f2073c155152d039617180d681c701e490a80b281c30f74167408381fe04aa024c66900910006000808281bf00041df40db80024ffa06bc0011e2903560008ef081a7000478340d180023e32067c0011b0503360008d68818f000466c40c18002337205fc0011e7d02de0008f2a816b000479c40b380023cea058c0011e8502b60008f3c81470004749409d8002337a04cc0011e8102260008d868103000473d40798002390a038c0011c4d01960008d3c80c70004717405f800235da02dc0011ec5015e0008efe809700046c040498002362201fc0011a8d00ee0008ed280530004771402180023b1a00ec0011a9d00460008ee0801b000477240099bb60006010804b0002004400685570012020403180171df63cd47a5842514ba16f401a801d2612168c147803b0822044c02f8f1e803b0204004804700c6005c00680210096000479a8425112a29742e285bd255e00447a58efb007e155c31186a30922122c8c691f1115a4cb485d83cb078a19fc3ef88c91ec23f9472680a327fa1b9c38986a7212e0072010c00100510046004808100c6005c006804900023cd421292af090229742e2803f008e012c31186a30aae00849728f53112a50dc726814f002100860318017001a0084000803f089e188c35184bd06ea0a1c661844c8097002400c800d00c6005c74e4049801a02240008063002e00fc00480470102188c3518049084a015c52e92af0b8a12042ab8895286e369c025951b29623812025c00d00c6005c00480810092015c31186a3004202240008425255e00fc52e85c5008e2254a1b8da70b7a113c25e85f90922122c8c683750d4e47c4456828722220f2c1e28cc3031213a404e8dd6809300340008063002e002489c8dee805300340408063002e00246f280571e690086006802100c500762638710801b19ac024804b001202040068425255e120452e85c50b7a011c00e802908b6018c31186a3002e3bcc0ae80651dea34243338efd006a4c242d1828f0076016c20881131dda1a7c05f818f1c5617ac456406580120204006842514ba17142de92af008e007403186230d46124424586671dfa0194761828f0fe6016c37586a7212e463418d87290ec6131c38883cb11590196004861100523bcc0258081001a109452e85c5008e007402480630c461a8c018921d112a1f848c687c5298d016e0048081051e018c37387f28053012422d80810012012c308805b0a8a003421292af0cd612040148ec30062023c3f087d90f8a217c72f82bb0c961454456402980c60124025805b001a19ac00486671dfa1cec0408425255e120452e85c50a8a0004014845b0c461a8c147837b0fe63bb4375815b286e02448e08e2a80b7000401480090102018c31186a3001a109452e92af0cd616f477a80cd0922122c1ca87410cce3bf4373855d00b50036000800c8097002400c81f88093012c00480190102018c00b807100f2162c0198453017637ec02b8075273601fc03285670092000453983dd1e25012622d8eef00923bd2025c009227219ac0048099015a155c023845b0102018c31186a318e6372402584251626297424085c5112a50dc232945b1b2902b604c866b00c6113c25e83750c3217e400480810c461a8c639804b084a2c4c24583950e8244449e7828709f206246ca8cc320ca3bb41b183e1013b0d34603409980120064040825900ae0d2a044c0090032018c00b91391b79020636a8063002e104a03cc1bf0aa242aa031c063010201e4004408180c63be203bc455072501c60048daf00ae0962033c2a700ed018e2df86770012018c45386f680c7000415c405f82ba0f748a8932680ab083c3a2400d8cd63bba004c00d0cee0022006c001001a0154799405d817a484202ac00d0012000400b8066804f15f41ba400d804e00346b84027801a005c294400d8012017c01380630019009e02e805f0012439c0a682ab2936005c02a866b089a4b1c2d192731d3a1c4c39d80271e3e149430583dd0aa201c49728f5303e212dc43a883112be1ecc4ab4071802e526c74e855108a602642cc81b71c99017602f80090d460174335800d9eba014c9fb86a30cfe30cc0068f5f1eae509c374405d802e00243358de5005a023c8d688670162005c004866b1bca014c02e80c31d3a033c059405d801252f415d866b002e3794016808f235a219c3f087c5089a4fdc02e852524de10dc90a8b1d054616dc72640638cd6002202fc00900be1894004801700a9017e00486a300be01c476d800d001209d49618e9b0cfe19ac08b8f5f1eba018c3b285c10f9e195432d8fd70c1651b2038c0810012005c972866b1dba01c413a80890133045c8748e9c8103002496180170cd6113476e8e9d010209d408b8f4b00c61f3c83887e71fae)) (q (ReplayFast.packedGroup 6 0xec0178275012a02c40388089017e30ccad480ad022e00fc04d91dd140642244fa403f8eca141421f9001012e00fc54f8ad915c655c4955847908ee0d945698351269a232c444856f0b12087431380830e260fcc8c0403faafa00fc03182c104c2196a04ac6750cd2023609080988113000c066800f0012013401d8275002201c405f8c332b5202b45688089009202a2044c44523a217d4576404da1ce0a9c98880bf186656a433a80ad01623da4aa04011801e00440044013801e00240a6815302a202d406b80119afa114425e80bf09f61574088400f8006022c06a80110166004c05180c3001e05340a78dad00f1004e03f80d5013219a4058807f00264a5c002401380fe004c00880b30006033406b8561005a01a45d683cf009a001203fc013002202cc06a8003019a430c3f087c5011202c468e807f01be1d940d58739089619542628121013a1e141fa8d1b0e5a16ec087408981aa19d40904013802202cc06a82bb00260af404c8089035618ac088408981aa0aec00880b30116028c86e800f036a053c03c4013806a0352008c0d50a0a015409080110025015631180068027035400180cd024202fc04c8023002602c402a80b480ff494c15180990c1e0482034c36700f2037c7b9405580aa028c00180cd005a4a5cace80d7029a05ac04985ab00f1016e01180b080ab0354007814f00f205740ad80b504e2035a019c121013202fc01a82cf0cca00cc05640358242004615e8098801f004400180cd0242026446087dd20e21f843e2802d001e3f3a019c5a307ca0f7405885dd01ad00460458003019a23043ee9071037e030c016803324920042019c003019a23043ee90710fc21f1401682bb2396003e0058d9f0199000e02380190066016c00b8785017e028c04e80c101aa002403f80910fc21f643e2805500f200d433a80b1011202d425c871f08f211dc001818f032202e415d80fb2396083c10982150b9a0b4c18e91908007016c00b80bf0032028c06a8033001201fc04887e10fbe43b433a80b1011202d42a68fe500aa01e425c84df0e2a1c7c23b8479006a1f647e08fdb0182031c07f813503aa044c08c8115018a003c00183d901ea01a416f803b0446089c2c4928e8113016c02a80790066002406a8019014601fc04887df21da1f647e087e10f8a022406b80410166482c073408980b600640518033001201fc02a8079006a02443ec8fc1013a1e140238189298a512c94a91910a66157405c80b3031e459c88b80fe80ab016c00b80330012035405f807f00aa011c04887e10f8a005c8e582bb2a7e001a02ac04700a901fe019805b0012027400c80a30f0a011c0a6815d029e056c05a807901ae00d43a2944b194a50dca828fe280b7035402d80990cd202c202dc0f9000a051403f8005003203e4661805b014601e40a7808680b7006405180f9000a0264014805a810f00ec7d8809880b7016c06b407f80660022033c611014602cc99684b708c21f843ec88310f8a43d2019d139000a019c05d8019002e43540c780a3017e035401980d705620f7495480a108a2053403f80b4806702748e780bb0866011c019838d030a141a033c0670103020489c80b48103035400c80a301ae0f7405d8ffd017e43540c7815f00ff047c8df800680fb1d9403e4071802e0012032c27501c1018e07880f301920ba2030d1050545017e225849e80b7113c0c483ad0e8e2c32012c54d0049015e2a6880880970d9c1a6811b1545004627b80b6800b02d406a8011000900feab88308800b001400e4021818600fa002c0d5000a028c0258d7d0012026401082ef13ee1994056402182ba0082025c0a3000a35f40618d7d007f00242a6815d019a00b408b921f0fba1f7c83890ed09ee074ca5180b6800b035400e800501a900a6059941100f1001606b80a307ba15340148005006a002422980bb255201d46fd856700fe29ca002c099014600a400480cd01ae4c4c08b87f70ff23f5c83891b1007e035c98987f920e21fdc7eb8005016d00fe02980ad264a3f3c01d820f21ce0aac2d183828053035406b80db01221f843e2803f008e02640148fcf00aa01e201fc03f01ae036c04887e10f8a1f64025808900be100c0149253234601941a488c9019d00fe06b80db01221f7c876804b007e00d4051805301221f7c876854d0e5e063c45682bb01fa10940568665013100fe045803f01861534451818f0e5d012e0458059005a030c04687dd0fbe41c4876804b0102153427b81171a46015a025c02d011a1f7c87693130145004600880b4809300e40044011802203e200ed5a9017d0046008801d009100568388403008a005487880608093029c004401d8132004400e80d5163a006402482ef163a0aa4025807925ea004c059404b805a05ec25c815718da1f643ee87df0162213c8388fe50a964ff426e871308ea1f5c1d780f3016e07ec7ff88a2803b035400c804b064e0072025c04b00f2067c0e4834921861f843e292528097055c010cfb10075004607c80110042526c0044021816a026401080ee80530af499980032995008606b80d521861f843e294ab0026038a008c099002243a4004401181ae006400881230042034c025805b04ea4c9440987e4804348143f080870f8a4c949d7809500c5004600c80110042007415e8013005a532c014921500e1) (q (ReplayFast.packedGroup 6 0x1486f8763001e11a4a4a8aa5288a06ac45682bb2586014c0078561219632ec06c921524ee035c0668009005a01a2007c1ab000e00148718012801715840d5922f000a001e0058007009e014402990cb001e110c25a84c9019a01e409080d50f0a027405b80b51caa00248618fc702ae01fc3ef80ad08ea3f9426e84e10a661c4c38b80b1214e1b12007d12f0162025406a400b800e013c02981ab21c6215c004905d001d001e02e81ab001201fc0058007103e1dac454400b802e0174004807f295206ac23584690a62215c03b4007824252a415d805d0012432c06680d521861f843e287dd20e2472c0058011000e15840884011a58a02b2003c017024252a415d805d0012432c06680d521861f843e29439007602743c2807f0b3a1a9c36486c30cea02c403e87b68007001c00280110076000c0048007002a0aac07c4015800648a4004400380060334861801501ae000c06680110076028c3ee9071003600f4016809d02ba053c05a802100f1006e06a80110076005406b80030116001c061801b140a0624002401b8552007200ac0d50146056c00180cd005a001c04c85770fc21f7c3e290ed003a188c01a806924a600bc1a480b51192019a001c007002200ec00180a3002a035401b80470132184415e801b0fc2208c3e282a1041e00ac1c880dd2b5202fc019826f0205006e99680290169005606b815b01aa02640028025225a494a003c007002200ec00a80090176513c0404015800e011c00b800308ea028c0458015016a115403780b3283a1c8c25c807925ea006c4644015800e004401d8037008e028c01480150fc100a604e926d012201e40ad80f6802b04843c2809d000611ec23e9133000e022c008803b006e011c05187c5002a32ec01586a703a2083c1ba9265239613cc2788349004a0aec018917d0e220bbc86e83d5020e06f200ac785013a11ec23e913301aa048406280cb00f249b43ec8fc1297219d405980b107120b847b4810e800f0484008803b0006028c04e8785019a001c00a9329001200b404787e10fba1f7c3e2907121da00a40178079031211ec23e803d2266045c8af84f7016602dc1c4805309e200c406c80c313e900c665d802b0d4e083c336807a805f0b549e7818f22ba02ca014d329001200b404e814f00f200f4010d387013d005600380110076000c05180b5002a05740a9800900f20a9c662944f26f6503422180b30ace404ca79853b17b202aca39810a802b001c008803b002a048406a811101da03540c2804c802b02d400a80790972000c23a80a30e3e002200ac0b5002a00840514015800e05cc008803b054e02d4051937b0166159c29d8af0800f048400b80a301ae005406a83dd005202d40af802f26f6001a017c0d702421c84307801700f2037c08f82e328120182014c01501ae028c06a83dd08a200a40178079030e3fe401f8062805f058c00a402981ae05441a78078802b033405180d7002e035406182b507ba290c34b92be802300440018475014600a46be80bf002a44e423d847d019a00bcad580cd022e114404e8785226612bc0828375016601e427185411bee064c05b805328e6226c3a48aa8802b35f405f80d5016a005443e800726f6015c03c40159afa02fc0c2803901aa08447ed87c50cea4c948e580b101320aec89d80cd005e09d40808223015a0b7c076807d26f6196c03c85c1016e153400a8879101100a606a82110022087c0018475014600240148079029e021c00b8121056601ac0568031024203540018189140a030c453867501620b84076402988ea4bd4059806f016a45f41a48073005100c63af80b480530844014401180220352014d265275e0232012c34922fa037a008c0d7043e000c051809d0f0a004401280b52452058c1588079050e088425780b2804b035c008802900f2028c0af80df09ca08440598025017e04748819264804b005c03a80cd004a012a014c01102da4dec06b80a30052005c22980991bf6033499282bd1fd6208403240298146035c0af84d100220f7405f80d10cc203b404c401181ae087c001847501460024018815b01261f843ef88411fca004405a8f7d0166010403c88c9069204740144041814602d40ad803101261f7c7f2800308ea087c25c84e10e4200a609080868023035c004815b0062024c3ef90ed0fb23f043f087c507ba087c0088079008202cc014805f03b2045c0668cbf057601a202fc4bd01ae00240ad85330ab214b40588765010d00a6004810901ad004616a93cf031e066c059400380060044051800300be03540078009024202fc04c8d7d0052035a02fc00f009200240b6917b0196554c00880bf08a635f484890e700be47540e286348023015406a400381aa003c004937b002206140014013801e0022001c011014601e4009800f0012000c06680258146035c1ee807901be009404c861129560af4ad586651fd6018405f80ad10421c4c032803b05564b1a012c0d7014601e40908187004a02d2008c0a300f2004c0078009000600440254063a8d62bac506809b0235012e05180d707ba01e4066804b2b5602fc87384530076046c06f827528d62a24569404b8146035c1ee8079010a037ca358a0b15d2026c01fc0d700f2028c0669155022e012a008c0a300f2004c00780090006033406080c7013a1e1400880b5009a) (ReplayFast.packedGroup 4 0x1aa000c00380010046005c3c280b1015e0012003c003001602fa000c00900e2035400c80070002033413d80ac800f001c05b40018022006421880ad1866005400b844f001e030c0008fd1007a0032008c015043e00640668297003610c451b92af018602b40be8ad71116000410f801500220124009805b00f203a4965856302aa49dc06b40198032000a00dc21f00b20a5c00a801d0862043451b801b017d007610f8059052e00542188b85146e100400dc0c3002e00047e84015802a3a94001400d8cca003200ac0710013035461980ac800f000c00d8007000202d400a80b30116117400480bd293641fc97d80e5017d006e75280158032033400080b300da0022003c0071d4a0064066803b01aa011481480088023181405f400781aa000400380ed0009003e9578a5d2492228c3a4802680170154000c0d50002001e04a80b08003001c00284bd266a005400081f5215e03e2000c007000a12f499a80150356438c00880d70ac2437c1e7800b055e000400780eb02fa2bf2000c001174e07bc05284f5003d005600381ab03ca097a008c1ab000e0014871800b03061cfc1fa929720fa010c9a7400b8f0a003c0058011276612040d58561292a001c865820b017a033404c8009016e4fac8614011807a15840d5800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35693 : (runProg 6 (evenMask 217) (s35693,get4 s35693 0) p35693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h36 h38 h44 h56 h71 h74 h85 h88 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s35693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z823,(R Z4751 u8 8),Z823,Z823⟩,⟨(R Z1658 u88 88),Z5606,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2695 u120 120),Z7026,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z189,Z3750,Z189,Z189⟩,⟨Z1014,(R (R Z4862 u8 8) u36 36),Z1014,Z1014⟩,⟨Z2170,(R Z6070 u104 104),Z2170,Z2170⟩,⟨(R u56 Z2880 56),(R Z7430 u88 88),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z5116,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,(R Z6570 u104 104),Z2380,Z2380⟩,⟨(R u121 Z3132 121),(R Z7654 u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z4444,Z712,Z712⟩,⟨(R Z1526 u22 22),(R Z5374 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2532 121),(R Z6857 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,Z7794,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,(R Z4768 u8 8),Z898,Z898⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨(R Z2748 u85 85),Z7305,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z294 u69 69),Z3829,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4906 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2227 44),Z6288,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R Z7453 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,Z4172,Z596,Z596⟩,⟨(R u27 Z1396 27),(R Z5151 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,Z6654,Z2420,Z2420⟩,⟨Z3178,(R (R Z7696 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z753,Z4524,Z753,Z753⟩,⟨Z1545,(R Z5432 u22 22),Z1545,Z1545⟩,⟨Z2578,Z6927,Z2578,Z2578⟩,⟨(R u56 Z3284 56),Z7836,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R (R Z4801 u8 8) u22 22),Z927,Z927⟩,⟨(R u101 Z1890 101),Z5789,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,(R (R Z7353 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z390,Z3875,Z390,Z390⟩,⟨(R u71 Z1193 71),Z5033,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2310 101),Z6389,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z7485,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,(R Z4276 u36 36),Z648,Z648⟩,⟨(R u91 Z1428 91),(R Z5193 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2442 44),Z6777,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3201,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z778,Z4596,Z778,Z778⟩,⟨(R u27 Z1572 27),(R (R Z5466 u22 22) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,(R (R Z6949 u34 34) u98 98),Z2626,Z2626⟩,Z3317⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3668,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z971 91),(R Z4836 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z5996,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2863 56),(R Z7376 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4000 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1329,Z5085,Z1329,Z1329⟩,⟨(R Z2354 u38 38),(R (R Z6546 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7540 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z691,(R Z4344 u22 22),Z691,Z691⟩,⟨Z1496,Z5334,Z1496,Z1496⟩,⟨Z2471,Z6830,Z2471,Z2471⟩,⟨Z3239,(R (R Z7768 u34 34) u98 98),Z3239,Z3239⟩⟩,⟨⟨Z807,Z4676,Z807,Z807⟩,⟨Z1622,(R Z5493 u22 22),Z1622,Z1622⟩,⟨Z2656,(R (R Z6997 u34 34) u98 98),Z2656,Z2656⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z827,(R Z4755 u8 8),Z827,Z827⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5656,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2699 u120 120),Z7032,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨Z1025,(R Z4869 u8 8),Z1025,Z1025⟩,⟨(R u44 Z2179 44),Z6085,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z6590,Z2389,Z2389⟩,⟨(R u121 Z3143 121),(R (R Z7663 u88 88) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4464,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1533,(R Z5379 u36 36),Z1533,Z1533⟩,⟨Z2548,(R Z6862 u104 104),Z2548,Z2548⟩,⟨(R u56 Z3272 56),(R Z7805 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R Z4781 u8 8),Z910,Z910⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5752,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2784,Z7317,Z2784,Z2784⟩⟩,⟨⟨(R Z298 u69 69),Z3837,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1139,Z4930,Z1139,Z1139⟩,⟨(R u44 Z2235 44),(R Z6318 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2946,(R Z7463 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z608,Z4192,Z608,Z608⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),Z6674,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3186,Z7721,Z3186,Z3186⟩⟩,⟨⟨(R u71 Z758 71),Z4544,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1549,(R Z5443 u22 22),Z1549,Z1549⟩,⟨(R Z2588 u98 98),Z6931,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3296,Z7849,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,(R (R Z4805 u8 8) u22 22),Z931,Z931⟩,⟨(R u101 Z1899 101),Z5850,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2813 56),(R (R Z7358 u34 34) u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3881,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u56 Z1208 56),Z5065,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2317 101),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),(R Z7506 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4296,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,(R Z5215 u22 22),Z1447,Z1447⟩,⟨(R u44 Z2446 44),Z6789,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3205,(R (R Z7756 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z784,Z4616,Z784,Z784⟩,⟨(R u91 Z1586 91),(R (R Z5471 u22 22) u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2633,(R Z6977 u88 88),Z2633,Z2633⟩,Z3339⟩⟩,⟨⟨⟨Z173,Z3691,Z173,Z173⟩,⟨(R u91 Z980 91),(R Z4842 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),Z6018,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2868 56),Z7386,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4016 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1345 74),(R Z5090 u22 22),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2367,(R (R Z6553 u34 34) u98 98),Z2367,Z2367⟩,⟨Z3093,Z7558,Z3093,Z3093⟩⟩,⟨⟨Z700,(R Z4364 u22 22),Z700,Z700⟩,⟨Z1501,(R Z5342 u36 36),Z1501,Z1501⟩,⟨(R Z2485 u104 104),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3247,(R Z7773 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨Z1629,Z5518,Z1629,Z1629⟩,⟨(R u56 Z2665 56),(R Z7001 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4759 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1787 u36 36),(R Z5670 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7295 u88 88),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3776,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1035,(R Z4876 u8 8),Z1035,Z1035⟩,⟨Z2214,Z6098,Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R (R Z7444 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,(R Z4132 u22 22),Z560,Z560⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R Z6610 u104 104),Z2404,Z2404⟩,⟨Z3155,(R Z7678 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z725,Z4480,Z725,Z725⟩,⟨Z1537,Z5406,Z1537,Z1537⟩,⟨Z2559,Z6879,Z2559,Z2559⟩,⟨Z3276,(R Z7810 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z916,(R Z4786 u8 8),Z916,Z916⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5761 u36 36),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2798,(R Z7337 u88 88),Z2798,Z2798⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3859,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5005,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6348,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7467 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z630,Z4244,Z630,Z630⟩,⟨(R u27 Z1404 27),Z5175,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),(R (R Z6721 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3193,(R (R Z7737 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z763,(R Z4560 u36 36),Z763,Z763⟩,⟨Z1553,(R Z5452 u22 22),Z1553,Z1553⟩,⟨(R Z2592 u98 98),Z6937,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z4810 u8 8) u22 22),Z935,Z935⟩,⟨(R u101 Z1940 101),Z5872,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2847,(R Z7362 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5073 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R (R Z6533 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,(R Z4316 u22 22),Z674,Z674⟩,⟨(R u21 Z1467 21),Z5305,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2450,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2450,Z2450⟩,⟨Z3209,(R (R Z7760 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R Z798 u8 8),Z4640,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5476 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,Z6983,Z2644,Z2644⟩,Z3353⟩⟩,⟨⟨⟨Z180,Z3727,Z180,Z180⟩,⟨Z990,(R (R Z4849 u8 8) u36 36),Z990,Z990⟩,⟨(R u121 Z2109 121),Z6044,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2872 56),Z7393,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4032 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1351,(R Z5095 u22 22),Z1351,Z1351⟩,⟨Z2372,(R (R Z6557 u34 34) u98 98),Z2372,Z2372⟩,⟨(R Z3101 u108 108),(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z704 74),Z4404,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z6845 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,Z7783,Z3259,Z3259⟩⟩,⟨⟨Z815,Z4728,Z815,Z815⟩,⟨Z1644,Z5540,Z1644,Z1644⟩,⟨Z2681,Z7008,Z2681,Z2681⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R Z4763 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1801,(R Z5710 u36 36),Z1801,Z1801⟩,⟨(R u101 Z2732 101),(R Z7299 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z287,Z3784,Z287,Z287⟩,⟨(R Z1040 u88 88),(R Z4896 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z6256 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4152 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1392 91),Z5145,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,(R Z6622 u104 104),Z2412,Z2412⟩,⟨Z3173,(R (R Z7692 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R Z749 u7 7),Z4508,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1541,(R Z5419 u22 22),Z1541,Z1541⟩,⟨(R Z2567 u34 34),(R (R Z6922 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3280,(R Z7815 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3591,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z922,(R Z4792 u8 8),Z922,Z922⟩,⟨(R u37 Z1882 37),(R Z5774 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2802 u120 120),Z7347,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3866,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1147 u88 88),Z5021,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2285 37),(R Z6370 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),Z7478,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4256 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,(R (R Z6769 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3197,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u71 Z768 71),(R Z4580 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1564 27),(R Z5462 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2616,Z6942,Z2616,Z2616⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R u27 Z954 27),(R Z4824 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z5974,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7372 u104 104),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z489 74),(R Z3984 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5079,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7527 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z681,(R Z4328 u22 22),Z681,Z681⟩,⟨Z1483,(R Z5316 u22 22),Z1483,Z1483⟩,⟨(R u44 Z2454 44),(R Z6825 u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3232,(R (R Z7764 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R Z803 u8 8),Z4656,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1614,(R Z5481 u22 22),Z1614,Z1614⟩,⟨Z2649,(R (R Z6992 u34 34) u98 98),Z2649,Z2649⟩,Z3372⟩⟩,⟨⟨⟨Z185,Z3745,Z185,Z185⟩,⟨Z1005,(R Z4857 u8 8),Z1005,Z1005⟩,⟨(R u44 Z2129 44),(R (R Z6062 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2876 56),(R (R (R Z7424 u34 34) u88 88) u98 98),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z511 74),Z4052,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1364 27),(R Z5100 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2376,(R (R Z6562 u34 34) u98 98),Z2376,Z2376⟩,⟨(R u57 Z3106 57),(R (R (R Z7649 u34 34) u88 88) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4424,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,Z5360,Z1516,Z1516⟩,⟨(R u121 Z2516 121),Z6850,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,Z7788,Z3264,Z3264⟩⟩,⟨⟨Z819,(R (R Z4736 u8 8) u22 22),Z819,Z819⟩,⟨(R Z1653 u88 88),(R Z5588 u36 36),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2688,(R Z7015 u104 104),Z2688,Z2688⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z824,(R Z4752 u8 8),Z824,Z824⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5615 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2696 u120 120),Z7027,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z190,Z3752,Z190,Z190⟩,⟨Z1015,(R (R Z4863 u8 8) u36 36),Z1015,Z1015⟩,⟨(R u44 Z2171 44),Z6078,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u56 Z2881 56),(R Z7431 u88 88),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4092,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R Z5117 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,Z6582,Z2381,Z2381⟩,⟨(R u121 Z3136 121),(R Z7655 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,Z4448,Z713,Z713⟩,⟨Z1527,(R Z5375 u36 36),Z1527,Z1527⟩,⟨Z2537,(R Z6858 u104 104),Z2537,Z2537⟩,⟨(R u56 Z3269 56),Z7795,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u22 22),(R Z4770 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1817 u103 103),Z5737,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R Z7308 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z295 u69 69),Z3830,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4909,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2229 44),Z6294,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),Z7455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4180,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1397 27),(R Z5152 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z6658,Z2421,Z2421⟩,⟨Z3179,Z7701,Z3179,Z3179⟩⟩,⟨⟨Z754,Z4528,Z754,Z754⟩,⟨Z1546,(R (R Z5433 u22 22) u36 36),Z1546,Z1546⟩,⟨Z2580,Z6928,Z2580,Z2580⟩,⟨Z3291,Z7837,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R Z4802 u8 8) u22 22),Z928,Z928⟩,⟨(R u101 Z1891 101),Z5793,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2807 56),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3876,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u71 Z1194 71),Z5039,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2311 101),Z6390,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4284,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z5199,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,(R Z6781 u88 88),Z2443,Z2443⟩,⟨Z3202,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z780,Z4600,Z780,Z780⟩,⟨(R u91 Z1580 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,(R (R (R Z6972 u34 34) u88 88) u98 98),Z2627,Z2627⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3670,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z973 91),(R Z4838 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u56 Z2019 56),(R Z5998 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2865 56),Z7383,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4004 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1330 u10 10),Z5087,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2356,(R (R Z6548 u34 34) u98 98),Z2356,Z2356⟩,⟨Z3052,(R Z7541 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z694 u10 10),(R Z4348 u22 22),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1498 u85 85),Z5338,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2477,Z6833,Z2477,Z2477⟩,⟨Z3240,(R Z7770 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z808,Z4684,Z808,Z808⟩,⟨Z1623,(R Z5507 u22 22),Z1623,Z1623⟩,⟨(R u56 Z2658 56),(R (R Z6998 u34 34) u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z828,(R Z4756 u8 8),Z828,Z828⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5657,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,Z7033,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1029,(R Z4871 u8 8),Z1029,Z1029⟩,⟨Z2207,Z6086,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z7440,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z5128 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z6592,Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R Z7673 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z717,Z4468,Z717,Z717⟩,⟨Z1534,(R Z5380 u36 36),Z1534,Z1534⟩,⟨Z2552,Z6870,Z2552,Z2552⟩,⟨(R u56 Z3273 56),(R Z7806 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,(R Z4782 u8 8),Z911,Z911⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5754 u36 36),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2788,(R (R (R Z7333 u34 34) u88 88) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u71 Z331 71),Z3841,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1140,(R Z4957 u22 22),Z1140,Z1140⟩,⟨(R u44 Z2236 44),(R Z6319 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),(R Z7464 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4212,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),Z5162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),Z6698,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3187,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u71 Z759 71),Z4548,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1550,(R (R Z5444 u22 22) u36 36),Z1550,Z1550⟩,⟨Z2589,(R Z6934 u88 88),Z2589,Z2589⟩,⟨Z3297,Z7851,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R (R Z4806 u8 8) u22 22),Z932,Z932⟩,⟨(R u101 Z1901 101),Z5851,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2815 56),(R (R Z7359 u34 34) u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3882,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u56 Z1210 56),Z5066,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2320 101),(R Z6488 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R Z7507 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4304,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u21 Z1449 21),(R Z5221 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u44 Z2447 44),Z6791,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3206,(R (R Z7757 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z787,Z4624,Z787,Z787⟩,⟨(R u91 Z1590 91),(R (R Z5472 u22 22) u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z6978 u88 88),Z2639,Z2639⟩,Z3341⟩⟩,⟨⟨⟨Z174,Z3692,Z174,Z174⟩,⟨(R u91 Z982 91),(R Z4846 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2096 121),Z6026,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2869 56),Z7387,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4020 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1347 74),(R Z5091 u22 22),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2368,(R (R Z6554 u34 34) u98 98),Z2368,Z2368⟩,⟨Z3096,Z7564,Z3096,Z3096⟩⟩,⟨⟨Z701,(R Z4368 u22 22),Z701,Z701⟩,⟨Z1503,Z5346,Z1503,Z1503⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6842 u34 34) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3251,(R Z7774 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨Z1631,Z5519,Z1631,Z1631⟩,⟨Z2675,Z7003,Z2675,Z2675⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4760 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1788 u36 36),Z5675,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7296,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3778,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1036 u88 88),(R Z4882 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2217 u108 108),Z6100,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R Z6612 u104 104),Z2406,Z2406⟩,⟨Z3158,(R (R Z7688 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z728,Z4488,Z728,Z728⟩,⟨Z1538,Z5409,Z1538,Z1538⟩,⟨(R Z2562 u34 34),Z6917,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3277,(R Z7811 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z918,(R Z4787 u8 8),Z918,Z918⟩,⟨(R u37 Z1878 37),(R Z5765 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2799,(R Z7338 u88 88),Z2799,Z2799⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3860,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5013 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6358,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2951 57),Z7474,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4248,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1421 91),Z5176,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z6727,Z2435,Z2435⟩,⟨Z3194,(R (R Z7738 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u71 Z764 71),(R Z4564 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1554 27),(R (R Z5454 u22 22) u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u98 98),(R Z6938 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z936,(R (R Z4811 u8 8) u22 22),Z936,Z936⟩,⟨(R u101 Z1941 101),Z5956,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2850,Z7366,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5076,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R (R Z6534 u34 34) u98 98),Z2341,Z2341⟩,⟨Z2998,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z675,(R Z4320 u22 22),Z675,Z675⟩,⟨Z1470,Z5312,Z1470,Z1470⟩,⟨Z2451,(R Z6820 u88 88),Z2451,Z2451⟩,⟨Z3210,(R (R Z7761 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R Z799 u8 8),Z4644,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R Z5478 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,Z6986,Z2646,Z2646⟩,Z3355⟩⟩,⟨⟨⟨Z181,Z3729,Z181,Z181⟩,⟨Z995,(R Z4852 u8 8),Z995,Z995⟩,⟨Z2112,(R Z6056 u88 88),Z2112,Z2112⟩,⟨(R u56 Z2873 56),Z7394,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4040 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1352 74),(R Z5096 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2373,(R (R Z6558 u34 34) u98 98),Z2373,Z2373⟩,⟨(R Z3102 u108 108),(R (R (R Z7646 u34 34) u88 88) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z705,Z4412,Z705,Z705⟩,⟨Z1510,(R Z5353 u36 36),Z1510,Z1510⟩,⟨(R u57 Z2493 57),(R (R Z6846 u34 34) u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,Z7784,Z3260,Z3260⟩⟩,⟨⟨Z816,Z4732,Z816,Z816⟩,⟨Z1645,Z5579,Z1645,Z1645⟩,⟨Z2682,(R Z7010 u104 104),Z2682,Z2682⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z872 65),(R Z4765 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z5718,Z1811,Z1811⟩,⟨(R u101 Z2734 101),Z7301,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨(R Z1041 u88 88),(R Z4901 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2222,Z6258,Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4156,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R Z6624 u104 104),Z2414,Z2414⟩,⟨Z3174,(R (R Z7693 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R Z750 u7 7),Z4512,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1542,(R Z5420 u22 22),Z1542,Z1542⟩,⟨Z2568,Z6923,Z2568,Z2568⟩,⟨(R u56 Z3281 56),(R Z7816 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R Z4797 u8 8),Z924,Z924⟩,⟨(R u37 Z1883 37),(R Z5776 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2803 u120 120),Z7349,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u71 Z380 71),Z3868,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1148,Z5022,Z1148,Z1148⟩,⟨(R u37 Z2291 37),(R Z6372 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2955 57),Z7482,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4260,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1425 91),Z5186,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2439,Z6770,Z2439,Z2439⟩,⟨Z3198,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u71 Z770 71),(R Z4584 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1565 27),(R Z5463 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z6943,Z2621,Z2621⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),(R Z4826 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z5986,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7373 u104 104),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z491 74),(R Z3988 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5081,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),(R (R (R Z6538 u34 34) u98 98) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7528 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z685,(R (R Z4332 u22 22) u36 36),Z685,Z685⟩,⟨Z1489,(R (R Z5317 u22 22) u36 36),Z1489,Z1489⟩,⟨Z2455,(R Z6826 u88 88),Z2455,Z2455⟩,⟨Z3233,(R (R Z7765 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z804,Z4664,Z804,Z804⟩,⟨Z1615,(R Z5487 u22 22),Z1615,Z1615⟩,⟨Z2651,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2651,Z2651⟩,Z3373⟩⟩,⟨⟨⟨Z186,Z3746,Z186,Z186⟩,⟨Z1008,(R Z4858 u8 8),Z1008,Z1008⟩,⟨(R u74 Z2150 74),(R (R Z6063 u34 34) u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u56 Z2877 56),(R (R Z7426 u88 88) u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z512,(R Z4064 u22 22),Z512,Z512⟩,⟨(R u27 Z1371 27),(R Z5101 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2377,(R (R Z6564 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u57 Z3110 57),(R (R (R Z7650 u34 34) u88 88) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4428,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1519,Z5361,Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z6852,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z7789,Z3265,Z3265⟩⟩,⟨⟨Z820,(R Z4738 u8 8),Z820,Z820⟩,⟨(R Z1654 u88 88),Z5591,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2689,Z7022,Z2689,Z2689⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z825,(R (R Z4753 u8 8) u22 22),Z825,Z825⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5636,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2697,Z7029,Z2697,Z2697⟩⟩,⟨⟨Z191,Z3753,Z191,Z191⟩,⟨Z1018,(R (R Z4865 u8 8) u36 36),Z1018,Z1018⟩,⟨(R u44 Z2172 44),Z6082,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2916 57),(R Z7432 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5124,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6586,Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R Z7656 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4452,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1528,(R Z5376 u36 36),Z1528,Z1528⟩,⟨Z2541,(R Z6860 u104 104),Z2541,Z2541⟩,⟨Z3270,(R Z7803 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u22 22),(R Z4776 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1854,Z5750,Z1854,Z1854⟩,⟨(R u56 Z2764 56),(R (R Z7310 u34 34) u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4910,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2230 44),(R (R Z6310 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),Z7458,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4184,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1398 27),(R Z5154 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,Z6660,Z2424,Z2424⟩,⟨Z3180,Z7702,Z3180,Z3180⟩⟩,⟨⟨(R u71 Z755 71),Z4532,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1547,(R Z5436 u22 22),Z1547,Z1547⟩,⟨Z2582,Z6929,Z2582,Z2582⟩,⟨Z3293,Z7839,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,(R (R (R Z4803 u8 8) u22 22) u36 36),Z929,Z929⟩,⟨(R u101 Z1892 101),Z5799,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2808 56),(R (R Z7356 u34 34) u98 98),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5058 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z6394,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R Z7503 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4288,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5211 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2444,(R (R Z6783 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3203,(R (R Z7754 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z781,Z4604,Z781,Z781⟩,⟨(R u91 Z1584 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,(R Z6973 u88 88),Z2630,Z2630⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3689,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z977 91),(R (R Z4839 u8 8) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6000 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2866 56),Z7384,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4008 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1331 u10 10),(R Z5088 u22 22),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2358,(R (R Z6550 u34 34) u98 98),Z2358,Z2358⟩,⟨Z3074,(R Z7544 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z698 74),(R Z4352 u22 22),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1499 u85 85),Z5340,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6835,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3245,(R Z7771 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z809,Z4688,Z809,Z809⟩,⟨Z1626,(R Z5508 u22 22),Z1626,Z1626⟩,⟨(R u56 Z2660 56),(R (R Z6999 u34 34) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3509,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z829,(R Z4757 u8 8),Z829,Z829⟩,⟨Z1765,(R Z5663 u36 36),Z1765,Z1765⟩,⟨(R u37 Z2703 37),Z7034,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3773,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1030,(R Z4874 u8 8),Z1030,Z1030⟩,⟨Z2209,Z6087,Z2209,Z2209⟩,⟨(R u121 Z2931 121),Z7441,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5129,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨(R u121 Z3149 121),(R Z7674 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨Z1535,Z5403,Z1535,Z1535⟩,⟨Z2554,Z6871,Z2554,Z2554⟩,⟨Z3274,(R Z7807 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z913,(R Z4783 u8 8),Z913,Z913⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5755 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2796,(R Z7334 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1141,(R Z4959 u22 22),Z1141,Z1141⟩,⟨(R u44 Z2239 44),(R Z6320 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2948 57),(R Z7465 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨(R u27 Z1402 27),Z5165,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2432 u103 103),Z6712,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3188,(R (R Z7735 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z760,Z4552,Z760,Z760⟩,⟨Z1551,(R Z5445 u22 22),Z1551,Z1551⟩,⟨(R Z2590 u98 98),Z6935,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R (R Z4807 u8 8) u22 22),Z933,Z933⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5854,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2824,(R (R Z7360 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3883,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u56 Z1219 56),Z5070,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2322 101),(R (R Z6494 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R Z7509 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u21 Z1455 21),Z5233,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2448 44),(R (R Z6796 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3207,(R (R Z7758 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z789,Z4628,Z789,Z789⟩,⟨(R u91 Z1591 91),(R Z5474 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,(R Z6980 u88 88),Z2641,Z2641⟩,Z3351⟩⟩,⟨⟨⟨Z175,Z3694,Z175,Z175⟩,⟨Z985,(R Z4847 u8 8),Z985,Z985⟩,⟨(R u121 Z2102 121),Z6038,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2870 56),Z7388,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4024 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1349 74),(R (R Z5092 u22 22) u36 36),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2369,(R (R Z6555 u34 34) u98 98),Z2369,Z2369⟩,⟨(R Z3099 u108 108),(R (R (R Z7633 u34 34) u88 88) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z702 74),Z4380,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,Z5349,Z1504,Z1504⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6843 u34 34) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3252,(R Z7775 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z813,Z4708,Z813,Z813⟩,⟨Z1636,Z5529,Z1636,Z1636⟩,⟨Z2676,Z7004,Z2676,Z2676⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4761 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1789 u36 36),Z5677,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7297 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z284,Z3780,Z284,Z284⟩,⟨(R Z1037 u88 88),(R Z4887 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2219 u108 108),Z6238,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z572 44),Z4144,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1390 91),(R Z5138 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z6618 u104 104),Z2407,Z2407⟩,⟨Z3166,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z737,Z4496,Z737,Z737⟩,⟨Z1539,Z5410,Z1539,Z1539⟩,⟨Z2563,(R Z6920 u88 88),Z2563,Z2563⟩,⟨(R u56 Z3278 56),(R Z7813 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3579,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z920,(R Z4788 u8 8),Z920,Z920⟩,⟨(R u37 Z1879 37),(R Z5771 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u120 120),(R Z7339 u88 88),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3861,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5014 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2276,(R (R Z6362 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u57 Z2952 57),Z7475,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4252,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1422 91),Z5177,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2436 44),Z6729,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3195,(R (R Z7739 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u71 Z765 71),(R Z4568 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1559 27),(R Z5457 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6940,Z2594,Z2594⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),(R (R Z4812 u8 8) u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5966,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7367,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z486 74),(R Z3976 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5077,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,(R (R Z6535 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7525 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z679,(R Z4324 u22 22),Z679,Z679⟩,⟨Z1476,(R Z5313 u22 22),Z1476,Z1476⟩,⟨(R u44 Z2452 44),(R Z6823 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3211,(R (R Z7762 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z801 u8 8),Z4648,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),(R Z5479 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,Z6988,Z2647,Z2647⟩,Z3357⟩⟩,⟨⟨⟨Z182,Z3742,Z182,Z182⟩,⟨Z1001,(R Z4853 u8 8),Z1001,Z1001⟩,⟨Z2117,Z6060,Z2117,Z2117⟩,⟨(R u56 Z2874 56),(R Z7399 u88 88),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4044 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1353 74),(R Z5097 u22 22),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2374,(R (R Z6559 u34 34) u98 98),Z2374,Z2374⟩,⟨(R Z3103 u108 108),(R (R (R Z7647 u34 34) u88 88) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z706,Z4416,Z706,Z706⟩,⟨Z1512,Z5354,Z1512,Z1512⟩,⟨(R u57 Z2499 57),(R (R Z6847 u34 34) u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,Z7786,Z3262,Z3262⟩⟩,⟨⟨Z817,(R Z4733 u8 8),Z817,Z817⟩,⟨Z1648,Z5584,Z1648,Z1648⟩,⟨Z2683,(R Z7013 u104 104),Z2683,Z2683⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z878 u85 85),(R Z4766 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1813 u103 103),Z5725,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2738 101),Z7303,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,⟨(R u21 Z1057 21),(R Z4902 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2224 44),Z6276,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),(R (R Z7451 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4160,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1394,(R Z5148 u36 36),Z1394,Z1394⟩,⟨Z2415,(R Z6626 u104 104),Z2415,Z2415⟩,⟨Z3176,(R (R Z7694 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z751,(R Z4516 u36 36),Z751,Z751⟩,⟨Z1543,(R (R Z5421 u22 22) u36 36),Z1543,Z1543⟩,⟨Z2571,(R Z6924 u104 104),Z2571,Z2571⟩,⟨(R u56 Z3282 56),(R Z7817 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3596,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z925,(R (R Z4799 u8 8) u22 22),Z925,Z925⟩,⟨(R u37 Z1885 37),(R Z5777 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,Z7350,Z2804,Z2804⟩⟩,⟨⟨(R u71 Z381 71),Z3873,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u21 Z1152 21),Z5026,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2304 101),Z6378,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),Z7483,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z645,Z4268,Z645,Z645⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2440 44),(R Z6771 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3199,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z773,(R Z4588 u36 36),Z773,Z773⟩,⟨(R u27 Z1566 27),(R (R Z5464 u22 22) u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z6944,Z2623,Z2623⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3665,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z967 91),(R Z4827 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),(R (R Z5990 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2861 56),(R Z7374 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z3992 u8 8) u22 22),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5082,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R (R (R Z6539 u34 34) u98 98) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7529 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z686,(R Z4336 u22 22),Z686,Z686⟩,⟨(R Z1494 u85 85),(R Z5318 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,(R Z6827 u88 88),Z2464,Z2464⟩,⟨Z3234,(R (R Z7766 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z805,Z4668,Z805,Z805⟩,⟨Z1620,(R Z5491 u22 22),Z1620,Z1620⟩,⟨(R u56 Z2652 56),(R (R Z6995 u34 34) u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3375⟩⟩,⟨⟨⟨Z187,Z3747,Z187,Z187⟩,⟨Z1011,(R (R Z4859 u8 8) u36 36),Z1011,Z1011⟩,⟨(R u74 Z2162 74),(R (R Z6064 u34 34) u98 98),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u56 Z2878 56),(R Z7428 u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5112,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,(R (R Z6566 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u57 Z3112 57),(R (R (R Z7651 u34 34) u88 88) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4432 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1521 u22 22),(R Z5363 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2525 121),Z6853,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3266 56),Z7791,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z821,(R (R Z4741 u8 8) u36 36),Z821,Z821⟩,⟨(R Z1656 u88 88),Z5601,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2693,Z7023,Z2693,Z2693⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z826,(R Z4754 u8 8),Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5653 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2698 u120 120),Z7030,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z192,Z3754,Z192,Z192⟩,⟨Z1019,(R (R Z4866 u8 8) u36 36),Z1019,Z1019⟩,⟨(R u44 Z2175 44),Z6084,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2923 57),(R (R Z7434 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5125,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,Z6588,Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R (R Z7661 u88 88) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4460,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1531,(R Z5377 u36 36),Z1531,Z1531⟩,⟨Z2545,(R Z6861 u104 104),Z2545,Z2545⟩,⟨Z3271,(R Z7804 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z908 u22 22),(R Z4777 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5751,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7312 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z297 u69 69),Z3835,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1138,Z4914,Z1138,Z1138⟩,⟨(R u44 Z2233 44),(R (R Z6312 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2945 121),(R Z7462 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4188,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1399 27),(R Z5155 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z6663,Z2427,Z2427⟩,⟨Z3181,Z7719,Z3181,Z3181⟩⟩,⟨⟨Z757,Z4536,Z757,Z757⟩,⟨Z1548,(R Z5441 u22 22),Z1548,Z1548⟩,⟨Z2585,Z6930,Z2585,Z2585⟩,⟨Z3294,Z7842,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3615,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z930,(R (R Z4804 u8 8) u22 22),Z930,Z930⟩,⟨(R u101 Z1898 101),Z5820,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2811 56),(R (R Z7357 u34 34) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1206,Z5062,Z1206,Z1206⟩,⟨(R u101 Z2316 101),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R (R Z7504 u88 88) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4292,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,(R Z5214 u22 22),Z1446,Z1446⟩,⟨Z2445,(R Z6785 u104 104),Z2445,Z2445⟩,⟨Z3204,(R (R Z7755 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z783,Z4612,Z783,Z783⟩,⟨(R u91 Z1585 91),(R (R Z5470 u22 22) u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R Z6976 u88 88),Z2632,Z2632⟩,Z3328⟩⟩,⟨⟨⟨Z172,Z3690,Z172,Z172⟩,⟨(R u91 Z979 91),(R Z4840 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2064,Z6010,Z2064,Z2064⟩,⟨(R u56 Z2867 56),Z7385,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4012 u8 8) u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1344,(R Z5089 u22 22),Z1344,Z1344⟩,⟨Z2365,(R (R Z6552 u34 34) u98 98),Z2365,Z2365⟩,⟨Z3089,Z7554,Z3089,Z3089⟩⟩,⟨⟨Z699,(R Z4360 u22 22),Z699,Z699⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6839 u34 34) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3246,(R Z7772 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z810,Z4692,Z810,Z810⟩,⟨Z1628,Z5509,Z1628,Z1628⟩,⟨Z2662,(R (R Z7000 u34 34) u98 98),Z2662,Z2662⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,(R (R Z4758 u8 8) u36 36),Z830,Z830⟩,⟨(R Z1786 u36 36),(R Z5664 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7035,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3775,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1031,(R Z4875 u8 8),Z1031,Z1031⟩,⟨Z2211,Z6096,Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5131,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,Z6598,Z2403,Z2403⟩,⟨(R u121 Z3150 121),(R Z7676 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,(R Z4476 u36 36),Z724,Z724⟩,⟨Z1536,Z5405,Z1536,Z1536⟩,⟨Z2556,Z6874,Z2556,Z2556⟩,⟨(R u56 Z3275 56),(R Z7808 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z914,(R (R Z4784 u8 8) u22 22),Z914,Z914⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5759 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2797,(R (R Z7335 u88 88) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u71 Z334 71),Z3858,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4963 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z6332,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2949 57),(R Z7466 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4228,Z621,Z621⟩,⟨(R u27 Z1403 27),Z5171,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2433 u103 103),(R Z6719 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3192,(R (R Z7736 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u71 Z761 71),(R Z4556 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1552,(R Z5447 u22 22),Z1552,Z1552⟩,⟨(R Z2591 u98 98),(R (R Z6936 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z934,(R (R Z4808 u8 8) u22 22),Z934,Z934⟩,⟨(R u101 Z1939 101),Z5866,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2845,(R (R Z7361 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5072,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2325,(R (R Z6496 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,Z4312,Z673,Z673⟩,⟨(R u21 Z1461 21),Z5282,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2449,(R Z6798 u104 104),Z2449,Z2449⟩,⟨Z3208,(R (R Z7759 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z796,Z4632,Z796,Z796⟩,⟨(R u91 Z1592 91),(R Z5475 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,(R (R Z6982 u34 34) u98 98),Z2642,Z2642⟩,Z3352⟩⟩,⟨⟨⟨Z176,Z3696,Z176,Z176⟩,⟨Z989,(R Z4848 u8 8),Z989,Z989⟩,⟨(R u121 Z2106 121),Z6040,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2871 56),Z7392,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4028 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1350 74),(R Z5093 u22 22),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2371,(R (R Z6556 u34 34) u98 98),Z2371,Z2371⟩,⟨Z3100,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z703 74),(R Z4384 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1506,Z5350,Z1506,Z1506⟩,⟨Z2488,(R (R Z6844 u34 34) u98 98),Z2488,Z2488⟩,⟨Z3257,Z7782,Z3257,Z3257⟩⟩,⟨⟨Z814,Z4724,Z814,Z814⟩,⟨Z1642,Z5530,Z1642,Z1642⟩,⟨Z2677,Z7007,Z2677,Z2677⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z4762 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,Z5691,Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z7298,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z285,Z3783,Z285,Z285⟩,⟨(R Z1038 u88 88),(R Z4888 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2220 u108 108),(R (R Z6254 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7448 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4148,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),Z5141,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R Z6620 u104 104),Z2409,Z2409⟩,⟨Z3172,(R (R Z7691 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z740,Z4504,Z740,Z740⟩,⟨Z1540,Z5415,Z1540,Z1540⟩,⟨(R Z2564 u34 34),Z6921,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u56 Z3279 56),(R Z7814 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,(R (R Z4789 u8 8) u36 36),Z921,Z921⟩,⟨(R u37 Z1880 37),(R Z5772 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2801 u120 120),(R (R Z7343 u34 34) u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3862,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R Z1146 u85 85),(R Z5018 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z6364 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2953 57),Z7476,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4255 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z6730,Z2437,Z2437⟩,⟨Z3196,(R (R Z7740 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z766,(R Z4572 u36 36),Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z5461 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z6941,Z2600,Z2600⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),(R Z4814 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),Z5970,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7371 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z488 74),(R Z3980 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5078 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R Z6536 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7526 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z680,(R Z4327 u22 22),Z680,Z680⟩,⟨Z1477,(R Z5315 u22 22),Z1477,Z1477⟩,⟨(R u44 Z2453 44),(R Z6824 u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3219,(R (R Z7763 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z802 u8 8),Z4652,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R Z5480 u22 22),Z1606,Z1606⟩,⟨(R u56 Z2648 56),Z6990,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3359⟩⟩,⟨⟨⟨Z184,Z3743,Z184,Z184⟩,⟨Z1002,(R Z4856 u8 8),Z1002,Z1002⟩,⟨(R u44 Z2118 44),(R (R Z6061 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2875 56),(R (R Z7401 u34 34) u98 98),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4048 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1355,(R Z5099 u22 22),Z1355,Z1355⟩,⟨Z2375,(R (R Z6560 u34 34) u98 98),Z2375,Z2375⟩,⟨Z3105,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4420,Z707,Z707⟩,⟨Z1513,Z5357,Z1513,Z1513⟩,⟨Z2511,(R Z6848 u104 104),Z2511,Z2511⟩,⟨Z3263,Z7787,Z3263,Z3263⟩⟩,⟨⟨Z818,(R Z4735 u8 8),Z818,Z818⟩,⟨Z1651,Z5587,Z1651,Z1651⟩,⟨Z2687,(R Z7014 u104 104),Z2687,Z2687⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z4767 u8 8),Z883,Z883⟩,⟨(R Z1814 u103 103),Z5735,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2740 101),Z7304,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4905,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u44 Z2226 44),Z6286,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R (R Z7452 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4164,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1395 27),(R Z5150 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R Z6628 u104 104),Z2418,Z2418⟩,⟨Z3177,(R (R Z7695 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u71 Z752 71),Z4520,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1544,(R Z5431 u22 22),Z1544,Z1544⟩,⟨Z2574,Z6926,Z2574,Z2574⟩,⟨Z3283,Z7833,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨Z926,(R (R Z4800 u8 8) u22 22),Z926,Z926⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5780 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2805 u120 120),Z7351,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u71 Z384 71),Z3874,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1173 u7 7),Z5029,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2307 101),Z6386,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z7484,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4272,Z647,Z647⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),Z6775,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3200,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z777,Z4592,Z777,Z777⟩,⟨(R u27 Z1571 27),(R (R Z5465 u22 22) u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2624,(R Z6947 u88 88),Z2624,Z2624⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3666,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z970 91),(R (R Z4828 u8 8) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),(R (R Z5992 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2862 56),(R Z7375 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z495 74),(R Z3996 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R (R (R Z6540 u34 34) u98 98) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7530 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z687,(R Z4343 u22 22),Z687,Z687⟩,⟨(R Z1495 u85 85),Z5333,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2465,(R (R Z6829 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3236,(R (R Z7767 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z806,Z4672,Z806,Z806⟩,⟨Z1621,(R Z5492 u22 22),Z1621,Z1621⟩,⟨(R u56 Z2654 56),(R (R Z6996 u34 34) u98 98),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3376⟩⟩,⟨⟨⟨Z188,Z3749,Z188,Z188⟩,⟨Z1012,(R (R Z4861 u8 8) u36 36),Z1012,Z1012⟩,⟨(R (R Z2164 u98 98) u108 108),Z6066,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2879 56),(R Z7429 u88 88),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4084 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z5115,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,(R (R Z6568 u34 34) u98 98),Z2379,Z2379⟩,⟨(R u57 Z3118 57),(R (R Z7652 u88 88) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z711,Z4440,Z711,Z711⟩,⟨(R Z1524 u22 22),Z5371,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2529 121),Z6855,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z7793,Z3267,Z3267⟩⟩,⟨⟨Z822,(R Z4744 u8 8),Z822,Z822⟩,⟨(R Z1657 u88 88),Z5602,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2694 u120 120),Z7025,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35693 ok35693)
