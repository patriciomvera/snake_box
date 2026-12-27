import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 1342130966160048162) (lf 1135043458626453624) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 1135030259722092640) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 6936714440123032567822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014782356905990) (lf 1035935126880305176) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124826914795126824) (lf 123154966904928) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1117015867253227672) (lf 1062927584633184270) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768221) (lf 1153002877057794068) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3825410057) (lf 1144021519011135528) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 810743600907714606) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 12013060164) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969537) (lf 8191201142220318539824) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1351717) (lf 105560633008192) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 9150611973642008690728) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943843) (lf 792718200033984520) (lf 16040943843) (lf 16040943843)) (node (lf 3375413) (lf 1153043558988234822) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 4094042157) (lf 116558702706772) (lf 4094042157) (lf 4094042157)) (node (lf 16040714383) (lf 135799215906830) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 846754799969337358) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 107215269888064) (lf 1204243) (lf 1204243)) (node (lf 864788446912512144) (lf 1026906487148806168) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14698569883) (lf 792718200235491354) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131196) (lf 792718201510559770) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6862900449933387776138) (lf 1144021519279570988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 1026937273742819412) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 135804450734150) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 8781641067768174051376) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 1117009265149542484) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 8412553061706957799468) (lf 12819325087) (lf 12819325087)) (node (lf 130307833233580) (lf 1153011673150554120) (lf 130307833233580) (lf 130307833233580)) (lf 3375425))) (node (node (node (lf 303109) (lf 107213927612460) (lf 303109) (lf 303109)) (node (lf 3288719399) (lf 1035920282936459304) (lf 3288719399) (lf 3288719399)) (node (lf 14832804051) (lf 103366105989128) (lf 14832804051) (lf 14832804051)) (node (lf 17249018101) (lf 8781641049076476379150) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981059645284720644) (lf 878294296917508126) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568007182266614972436) (lf 9371729699350954491928) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232520860) (lf 1062947929356861476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140203773386943) (lf 8707863086577828479002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 1008913530995081268) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026805) (lf 7084306415907579953182) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 1153042462899437660) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1071960072789737532) (lf 3260687) (lf 3260687))) (node (node (lf 11342766215) (lf 1035951072684589152) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 9372062976718496792620) (lf 141300197744817) (lf 141300197744817)) (node (lf 1076488969238724782) (lf 4698177544) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3162443))) (node (node (node (lf 91269532598407) (lf 136349106659448) (lf 91269532598407) (lf 91269532598407)) (node (lf 855780697969049742) (lf 98965711093812) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711868629) (lf 140749501890568) (lf 16711868629) (lf 16711868629)) (node (lf 17114816699) (lf 6936768486617095995412) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080579607) (lf 864783496760524840) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 783718704608559144) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 1071955129416925232) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023611969) (lf 999889283538518052) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459918) (lf 1035935129162006586) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187741) (lf 9150359772062875484200) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121098343) (lf 78070023307272) (lf 8121098343) (lf 8121098343)) (node (lf 3277089) (lf 999920069864292420) (lf 3277089) (lf 3277089))) (node (node (lf 3288670217) (lf 1135032463510175844) (lf 3288670217) (lf 3288670217)) (node (lf 1459212463387459588) (lf 9371900858127027437632) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 111830139851395718072385586) (lf 1071978764487606280) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3293533)))) (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1035953266137808996) (lf 6375989319) (lf 6375989319)) (node (lf 8121131061) (lf 8191093037137563779086) (lf 8121131061) (lf 8121131061))) (node (node (lf 96216999387271) (lf 1134990678310223896) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 1117018061578109028) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255152219) (lf 1112519959374577678) (lf 8255152219) (lf 8255152219)) (node (lf 139105067049149) (lf 1071938082557181972) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101165338640532) (lf 878307491996762156) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825541145) (lf 1144009973333737518) (lf 3825541145) (lf 3825541145)) (node (lf 1843421) (lf 120958292295748) (lf 1843421) (lf 1843421)) (node (lf 141304224555201) (lf 96761721421872) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 55528894341157) (lf 1135012668542779456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1144006672785473576) (lf 1564735) (lf 1564735)) (node (lf 62129722662957) (lf 990876586591076360) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522869) (lf 8707863122861712195676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 136349912006776) (lf 7315234853) (lf 7315234853)) (node (lf 15034073232) (lf 98415820259336) (lf 15034073232) (lf 15034073232)) (node (lf 16443416757) (lf 78070023749646) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570256915) (lf 123158389817440) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 6641539518842936737816) (lf 483379) (lf 483379)) (node (lf 53332555817045) (lf 1062947928685772826) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 8707709964190497603610) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618172539877081226) (lf 1035935128356700206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124059) (lf 125354795466852) (lf 4094124059) (lf 4094124059)) (node (lf 7315693605) (lf 129754385449030) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 9445732861622180626480) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 1008923977362178134) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 864785693971841068) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 990888681219162120) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 102264246198330) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 810742500590780460) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803989) (lf 12013060104) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 963877533244899358) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 8265006119719660945432) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825498701911) (lf 846775148047990832) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 792723699068698660) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6375596047) (lf 98965375549492) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860085) (lf 783713204097630238) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927719) (lf 1112519964743286878) (lf 7449927719) (lf 7449927719)) (node (lf 3522835) (lf 9445723861019995635772) (lf 3522835) (lf 3522835))) (node (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 1008901981559586862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129856946225) (lf 130849266237448) (lf 62129856946225) (lf 62129856946225)) (lf 3359055))) (node (node (node (lf 1188972293469052934) (lf 139647641542782) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1071961176664227982) (lf 1008908580776837178) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761433) (lf 806225706689396750) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 8191147083631627206676) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 1008913530189774888) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 1026913084487008296) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194654) (lf 135802303053884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889525345) (lf 990882084149575716) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6509813785) (lf 1116999922454822970) (lf 6509813785) (lf 6509813785)) (node (lf 103916399599773) (lf 8265006128515753967656) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584129065) (lf 1071934784021839880) (lf 7584129065) (lf 7584129065)) (node (lf 3309861) (lf 1062971565098647620) (lf 3309861) (lf 3309861))) (node (node (lf 101716705222821) (lf 126456924340326) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007251) (lf 1153052355081388040) (lf 2007251) (lf 2007251)) (lf 3473761)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 7315267629) (lf 864774701003046936) (lf 7315267629) (lf 7315267629)) (node (lf 6375989263) (lf 1117019159479058534) (lf 6375989263) (lf 6375989263)) (node (lf 7852564565) (lf 792711604306575374) (lf 7852564565) (lf 7852564565))) (node (node (lf 113811198828687) (lf 86871888715806) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751783057) (lf 136349106503792) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255135771) (lf 98416223371284) (lf 8255135771) (lf 8255135771)) (node (lf 141304224653533) (lf 8707863083279293595668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1270064576834289691) (lf 1026927928967725100) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12416622761) (lf 1135006072613863476) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 135804584968260) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124213952) (lf 1071953475719954480) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 99517145063587) (lf 963886881576763476) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 8264925065921484406828) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314407980) (lf 1153006175592333320) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 8781713150650979549278) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597603) (lf 83572548526104) (lf 1597603) (lf 1597603)) (node (lf 130304812916909) (lf 1008893187614048286) (lf 130304812916909) (lf 130304812916909)) (node (lf 8043744303020015894674) (lf 98416625664008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 1071934784022282254) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 10470121584) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 6641584554839210524696) (lf 1532083) (lf 1532083)) (node (lf 1567320846287716436) (lf 806241101328810020) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 115457138711704186634747966) (lf 1062934181703090202) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121508719730837) (lf 1135002772938129454) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 1117019161895043174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497681061) (lf 135805658841158) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 990895278289092668) (lf 3195149) (lf 3195149))) (node (node (lf 8412526037914533249156) (lf 117657073221718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575929) (lf 8412724198492798189612) (lf 4362575929) (lf 4362575929)) (node (lf 69826438291503) (lf 1153018270220419080) (lf 69826438291503) (lf 69826438291503)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 117657408987222) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 1116987275252531244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 135804584968200) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136316053) (lf 86870747643934) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1116976278525575192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418639) (lf 98418102419504) (lf 69825364418639) (lf 69825364418639)) (node (lf 70927023841393) (lf 846766894463025188) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122606218076311) (lf 1135014320561684532) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311917) (lf 9150593953745941037086) (lf 68723839311917) (lf 68723839311917)) (node (lf 135255904018658) (lf 1153052358504087662) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408153) (lf 8781713131959281877052) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 7084387492795500675124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8657969261) (lf 129749620408328) (lf 8657969261) (lf 8657969261)) (lf 3490133))) (node (node (node (lf 2195460) (lf 878294296514854936) (lf 2195460) (lf 2195460)) (node (lf 35737416622121) (lf 1116994971833925690) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101239449) (lf 792711603165724686) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 846758098504220692) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 1134999475544096808) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 1112518862949941308) (lf 1843297) (lf 1843297)) (node (lf 70926621089857) (lf 1153011673150832676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 158336117096472) (lf 963875882702389312) (lf 158336117096472) (lf 158336117096472)) (node (lf 106115557138589) (lf 963862686750916648) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449976939) (lf 81368424022024) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 1153051255569743940) (lf 3195179) (lf 3195179))) (node (node (lf 101166412513444) (lf 1144040762276560998) (lf 101166412513444) (lf 101166412513444)) (node (lf 876635) (lf 1144019866925006912) (lf 876635) (lf 876635)) (node (lf 2023635) (lf 8117234003248553295886) (lf 2023635) (lf 2023635)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 92369446895656) (lf 7315365933) (lf 7315365933)) (node (lf 1958095) (lf 1144050653250650224) (lf 1958095) (lf 1958095)) (node (lf 16712114405) (lf 8707655914397899292686) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574581174410) (lf 94568470110252) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106114751733905) (lf 711654513232298008) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853147) (lf 1112518860265586708) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527037) (lf 738675005982015514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120407194837147) (lf 1116987274916986924) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 1135009371148746810) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 135805658841156) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 1062946276331012144) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436579) (lf 1026937276360065108) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 130307900350637) (lf 990882084149297160) (lf 130307900350637) (lf 130307900350637)) (lf 3178813))) (node (node (node (lf 1409359877) (lf 86871083409438) (lf 1409359877) (lf 1409359877)) (node (lf 129754989985965) (lf 810740301567524904) (lf 129754989985965) (lf 129754989985965)) (node (lf 51132995510293) (lf 98417296834568) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023655) (lf 1062927584633339918) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 138548935221372) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286613) (lf 774702706307989528) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218653) (lf 990882084149420068) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 1062934181703106586) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 990895282651873428) (lf 864790093830291508) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150620029082) (lf 1135043456009207928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 129757741858980) (lf 999920075568562268) (lf 129757741858980) (lf 129757741858980)) (node (lf 3326221) (lf 1153024867290349628) (lf 3326221) (lf 3326221))) (node (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 4362543153) (lf 9150611975841031946284) (lf 4362543153) (lf 4362543153)) (node (lf 140203773452463) (lf 999902477677985800) (lf 140203773452463) (lf 140203773452463)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 126456924602470) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 837768496401563700) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038163) (lf 135805524606984) (lf 14967038163) (lf 14967038163)) (node (lf 16980599003) (lf 738671707447132180) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822230220957885309074) (lf 1144021518340046878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 954849992890810398) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 999895880608145456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 8781496945983028166692) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592719) (lf 954870335869190202) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900734477227950124) (lf 8264916056523206393896) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1108016365720846502) (lf 738668406630367240) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277083) (lf 122052099489860) (lf 3277083) (lf 3277083))) (node (node (lf 26940786647049) (lf 125357412712548) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9150593965840568942644) (lf 581699) (lf 581699)) (node (lf 13577380161132323242032) (lf 1062970465587003400) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539287))) (node (node (node (lf 1171471) (lf 1008889888743620632) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 1116998270368809024) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040033) (lf 98415820718094) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658419772) (lf 990873288056537108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 954857689472204844) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 1153024870713393212) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002361) (lf 9445804912619148918820) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 303139) (lf 1026926277485690944) (lf 303139) (lf 303139)) (node (lf 139101174472861) (lf 9298167911833444024360) (lf 139101174472861) (lf 139101174472861)) (node (lf 1007723) (lf 1062930883167813640) (lf 1007723) (lf 1007723)) (node (lf 3440943) (lf 1071977664975962182) (lf 3440943) (lf 3440943))) (node (node (lf 3959808035) (lf 138551552344176) (lf 3959808035) (lf 3959808035)) (node (lf 1925327) (lf 1035944470044786772) (lf 1925327) (lf 1925327)) (node (lf 2056371) (lf 9445399576558056931342) (lf 2056371) (lf 2056371)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 1342130966965370924) (lf 1144050654123114616) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794187) (lf 1144037459111051360) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 738668408778031118) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430647814) (lf 83572212760600) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11216124835161333678124) (lf 1117015862554853472) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 1062947927880466446) (lf 1794139) (lf 1794139)) (node (lf 141304224768189) (lf 990873288056553492) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10330428896601853558792) (lf 878300894926897196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 864786796436258862) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 7986528324) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 8707709976285125509168) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 29140078370853) (lf 107215269527616) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 1035920280788975656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846282987) (lf 846761396367736840) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 1071986461069115462) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 123155772473440) (lf 59927477755949) (lf 59927477755949)) (node (lf 1843407) (lf 135802302988339) (lf 1843407) (lf 1843407)) (node (lf 16980549813) (lf 8191201123528620867598) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 116558702665812) (lf 1543675923) (lf 1543675923)) (node (lf 864788446778294416) (lf 85772108431384) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16846119067) (lf 846761396367941658) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345000124) (lf 8191147086930162090010) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043492070650799079562) (lf 878307492130979886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1026943870812586080) (lf 1531963) (lf 1531963)) (node (lf 6778806341) (lf 122057803939910) (lf 6778806341) (lf 6778806341)) (node (lf 3547567) (lf 9445723854422925869104) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 1135023663659057236) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 9297996777246626889772) (lf 17114325179) (lf 17114325179)) (node (lf 138554371817644) (lf 846773490995822600) (lf 138554371817644) (lf 138554371817644)) (lf 3408193))) (node (node (node (lf 565253) (lf 95667176431662) (lf 565253) (lf 565253)) (node (lf 4228259887) (lf 92368641327144) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 12013043720) (lf 14295916693) (lf 14295916693)) (node (lf 16712114361) (lf 8707863079980758712334) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321931657363) (lf 864777999202385950) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 8264952076524132401176) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135028616763703452) (lf 1071946878650048548) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 9445795899922336022554) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080563215) (lf 1026919680415924276) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026797) (lf 8264898036627138740254) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927779) (lf 1153057309057876060) (lf 7449927779) (lf 7449927779)) (node (lf 3293455) (lf 1153024867290366012) (lf 3293455) (lf 3293455))) (node (node (lf 15503532199) (lf 123154631360608) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 8264952088618760306734) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144045712696787118) (lf 120952453627912) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3195211))) (node (node (node (lf 9740061028098481635332) (lf 136352529252472) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731410598) (lf 1135006071808557108) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1843415) (lf 140746079264776) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 792714902841458708) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 878307491728326696) (lf 1677910023) (lf 1677910023)) (node (lf 2023609) (lf 864783497901375528) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 1153018270220443696) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590897) (lf 1062939679261229092) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 999903581552427150) (lf 102263910432826) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472891) (lf 8264925063722461151272) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584145449) (lf 990869989521211400) (lf 7584145449) (lf 7584145449)) (node (lf 3178789) (lf 1062970465587003460) (lf 3178789) (lf 3178789))) (node (node (lf 3825541129) (lf 1144039659006836836) (lf 3825541129) (lf 3825541129)) (node (lf 1459221259480481796) (lf 963875880890449984) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023669) (lf 1153043558988234760) (lf 2023669) (lf 2023669)) (lf 3342685)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 3288703013) (lf 85772108693528) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 8389566565) (lf 8707601871202370748430) (lf 8389566565) (lf 8389566565))) (node (node (lf 113809185431687) (lf 1135014318682636312) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318524526737) (lf 126453501788262) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241869851) (lf 1153019920428040206) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 1153002877057810452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 1008900883859898412) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 837768497206870068) (lf 8120639529) (lf 8120639529)) (node (lf 17248821469) (lf 122052099473459) (lf 17248821469) (lf 17248821469)) (node (lf 141303956119745) (lf 990888681219326000) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88253503491431971867082756) (lf 1135014321366990912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930605) (lf 999883785980035080) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 8781713149551467921500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 7315365933) (lf 138548935262332) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 135799215603720) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 990869989521653774) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82814444134824463330082835) (lf 125354795688036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417827) (lf 711652311524687896) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 1071955127940530202) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 9445579727140221845530) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 95666840666158) (lf 103914386186389) (lf 103914386186389)) (node (lf 8254890043) (lf 1117018062383415396) (lf 8254890043) (lf 8254890043)) (node (lf 7852564549) (lf 129750358917190) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8781713125362212110384) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 1026938372113596502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 999895880608120840) (lf 69826572574823) (lf 69826572574823)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 105562781081664) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 837764098355052588) (lf 3154436111) (lf 3154436111)) (node (lf 16443416725) (lf 120958292295688) (lf 16443416725) (lf 16443416725)) (node (lf 8523849851) (lf 9445795893325266255886) (lf 8523849851) (lf 8523849851))) (node (node (lf 86321931657349) (lf 1008893187278503966) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 1008889886931681304) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690001951) (lf 1112492473865175088) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 8117360116132747804708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375858207) (lf 107214464221236) (lf 6375858207) (lf 6375858207)) (node (lf 68723570860077) (lf 8264952079822667284510) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1153043562411065438) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 8707863105269526151228) (lf 3227925) (lf 3227925))) (node (node (lf 15503581351) (lf 1135030260728823904) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 9150593962542034059310) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657969263) (lf 140746078846984) (lf 8657969263) (lf 8657969263)) (lf 3375445))) (node (node (node (lf 1188972293469052932) (lf 139647641436227) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1450033) (lf 1026922979286351930) (lf 1450033) (lf 1450033)) (node (lf 16711868569) (lf 693632411363393550) (lf 16711868569) (lf 16711868569)) (node (lf 70926889607261) (lf 8707655917696434176020) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10671562903) (lf 1026913083346157608) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 1035920283741765672) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161129118) (lf 990895278289027123) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889525313) (lf 999889283538534436) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6510092319) (lf 1144021520219095098) (lf 6510092319) (lf 6510092319)) (node (lf 139100906021037) (lf 8412580081105698816040) (lf 139100906021037) (lf 139100906021037)) (node (lf 8120999977) (lf 1152999578522468360) (lf 8120999977) (lf 8120999977)) (node (lf 3375401) (lf 1071978764487606340) (lf 3375401) (lf 3375401))) (node (node (lf 828759099802173604) (lf 1117019160754192486) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12027736550504384708614) (lf 9371954901322555981888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007219) (lf 6493920524759159963662) (lf 2007219) (lf 2007219)) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 368677) (lf 1026904287588679704) (lf 368677) (lf 368677)) (node (lf 7449731087) (lf 1135033558256975974) (lf 7449731087) (lf 7449731087)) (node (lf 7852564533) (lf 792711604440793102) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 107212988186654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751766697) (lf 138548129792112) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 135799618715668) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653501) (lf 9445732846229017837588) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1270064576834265106) (lf 1035935128222482476) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416622745) (lf 864793393506025530) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 129754385449028) (lf 7181475939) (lf 7181475939)) (node (lf 1157564758855778496) (lf 1153018270220582960) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125905424130211) (lf 1008922874092453972) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 783720900679024684) (lf 4228243487) (lf 4228243487)) (node (lf 13429788191944845590572) (lf 792723697592205320) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 9445795937305731367006) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 107212585435160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 86871083188254) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 84670381506568) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 1152999578522910734) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 13087506544) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 1567320846489067604) (lf 846766893926080548) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 115457138711704186634616894) (lf 1071941381092048922) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103364630364308) (lf 1135014320159031342) (lf 103364630364308) (lf 103364630364308)) (node (lf 138001394393243) (lf 136349911810160) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079461) (lf 140749501890630) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 999902477678051388) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575921) (lf 1008900882047959084) (lf 4362575921) (lf 4362575921)) (node (lf 110621361578709332567834702) (lf 103358656905224) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 123154967126112) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 864786795630952494) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 129749620252680) (lf 52232641470535) (lf 52232641470535)) (node (lf 8255266875) (lf 8707556838504631844884) (lf 8255266875) (lf 8255266875))) (node (node (lf 117110136348821) (lf 1116979578335592478) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 756691609286148126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 96765009772592) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 846766894597242916) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 9371954882630858309662) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720846502) (lf 1153057310265835630) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490073) (lf 9445795918614033694780) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663433) (lf 1035953267949748324) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620096901296) (lf 9297996781644673400884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584194609) (lf 130849266253832) (lf 7584194609) (lf 7584194609)) (lf 3359063))) (node (node (node (lf 17985536004) (lf 878300893584719896) (lf 17985536004) (lf 17985536004)) (node (lf 62125695688745) (lf 1135009370343440442) (lf 62125695688745) (lf 62125695688745)) (node (lf 2040021) (lf 846754799298174990) (lf 2040021) (lf 2040021)) (node (lf 70926889361469) (lf 8707709960891962720276) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546503) (lf 92368305782824) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 783720903631814700) (lf 2023591) (lf 2023591)) (node (lf 70925010329693) (lf 1071960072789655603) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 8707854084876131860516) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 158336117375006) (lf 963877535526600768) (lf 158336117375006) (lf 158336117375006)) (node (lf 139101174472885) (lf 8412724196293774934056) (lf 139101174472885) (lf 139101174472885)) (node (lf 893035) (lf 81368558239752) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 1153052355081388100) (lf 3309867) (lf 3309867))) (node (node (lf 101166882300070) (lf 136348770959472) (lf 101166882300070) (lf 101166882300070)) (node (lf 1486246157188972610) (lf 9298276011418640646208) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2023603) (lf 8191020979543525720078) (lf 2023603) (lf 2023603)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 892973) (lf 94568470151212) (lf 892973) (lf 892973)) (node (lf 1695887) (lf 1144052852273938544) (lf 1695887) (lf 1695887)) (node (lf 16712114389) (lf 8781442890692871716878) (lf 16712114389) (lf 16712114389))) (node (node (lf 7600842271574514024582) (lf 107214464581684) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544936) (lf 756690509506084888) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 1071955127537877012) (lf 14967070931) (lf 14967070931)) (node (lf 139104664395965) (lf 8117306067439661121562) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102814874558611) (lf 1116999921515298860) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 1008911880117026880) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 140749501890628) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 1071953475719970864) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 1035944475614822484) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 810742498443296812) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 999889283538255880) (lf 139104127639725) (lf 139104127639725)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 107212988088350) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961380) (lf 864783497096069160) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879364) (lf 135800692178952) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 1071934784022298638) (lf 2023639) (lf 2023639))) (node (node (lf 10182836929063844724740) (lf 138551552606332) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93089501971846011145191444) (lf 6641611576436974796824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139103053717661) (lf 999889283538378788) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 1071941381092065306) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120958896808084) (lf 878307492533633076) (lf 120958896808084) (lf 120958896808084)) (node (lf 1126003273486450842) (lf 1144050655263965304) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134155788370084) (lf 1112518865097424988) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162383) (lf 990895278289109052) (lf 3162383) (lf 3162383))) (node (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 8657575985) (lf 9298185928430976794668) (lf 8657575985) (lf 8657575985)) (node (lf 140203773255855) (lf 1062952873400696840) (lf 140203773255855) (lf 140203773255855)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 9664815216) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 864790094165835828) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 130853897093128) (lf 14967038103) (lf 14967038103)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822230218758660702340) (lf 878296496611885096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 1008893188419354654) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 1062947930162167856) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808577) (lf 9445579732637779984420) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771350710796430) (lf 1008908580441292858) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11658900736126696718380) (lf 8412490009113151242280) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7584145509) (lf 792711602964119560) (lf 7584145509) (lf 7584145509)) (node (lf 3293467) (lf 129749620408388) (lf 3293467) (lf 3293467))) (node (node (lf 3288670245) (lf 1117018061242564708) (lf 3288670245) (lf 3288670245)) (node (lf 1728707) (lf 1035926877858742324) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 1071977664975962120) (lf 958515) (lf 958515)) (lf 3178845))) (node (node (node (lf 25840603750407) (lf 1008913529116033048) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446957) (lf 1135012668878323776) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843353) (lf 135799216062478) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672658288700) (lf 999880487445495828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1134999474403246120) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 1008900885000749100) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922204) (lf 1153024867290767420) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002337) (lf 846773491532791856) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11208532131) (lf 1026927930309902400) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 9371954888128416448552) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040960235) (lf 1071938082556772360) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 1153042459476590662) (lf 3178801) (lf 3178801))) (node (node (lf 7181033507) (lf 139647305891952) (lf 7181033507) (lf 7181033507)) (node (lf 1695883) (lf 1026943867859796064) (lf 1695883) (lf 1695883)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 1342130966965354530) (lf 1144050657881211000) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925259) (lf 9298276029010826690656) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 738668408912248846) (lf 8389599349) (lf 8389599349))) (node (node (lf 1216014783430770703) (lf 107212585173016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11216124835161333661736) (lf 1144037460319125600) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376104027) (lf 1062927585371848718) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 999880487445512212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893333) (lf 878304193461829676) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 95667981516846) (lf 4362543129) (lf 4362543129)) (node (lf 17248821471) (lf 16576462916) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751841) (lf 8781496952580097933360) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 55528357437477) (lf 1116998270033264704) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 9150620980841263448104) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 84666958954504) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 1153051255569743942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 7315267629) (lf 125354795728996) (lf 7315267629) (lf 7315267629)) (node (lf 1695889) (lf 16576462899) (lf 1695889) (lf 1695889)) (node (lf 16443547861) (lf 8707709957593427836942) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812111379) (lf 116561320050772) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1116978479696379928) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 98416626008090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 8781442897289941483546) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618172539944263818) (lf 954870335063883822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228358203) (lf 123155772211296) (lf 4228358203) (lf 4228358203)) (node (lf 7852630117) (lf 135804584968262) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 8707863098672456384560) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 96761587040264) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 98965711314996) (lf 2483200005) (lf 2483200005)) (node (lf 3288719375) (lf 1116985076229275688) (lf 3288719375) (lf 3288719375)) (node (lf 121510330785941) (lf 16576446472) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018041) (lf 8781650056275731136526) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516071190675) (lf 878307491057238046) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 810731503327019032) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232471708) (lf 1153057305299779620) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445881521099734106302) (lf 6936768495413189017636) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375596055) (lf 1026927929504596020) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311931) (lf 756691606333358110) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913024071) (lf 1062971569863491678) (lf 6913024071) (lf 6913024071)) (node (lf 3326223) (lf 8707854098070271393852) (lf 3326223) (lf 3326223))) (node (node (lf 11745419427) (lf 123158389456992) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 810743597954924590) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144045712428351662) (lf 122052099473416) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3244363))) (node (node (node (lf 1188963496369373188) (lf 138548129915004) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071953480082833550) (lf 1144013271063314484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711950551) (lf 140754065293320) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 792714902975676436) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 954855490448949288) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 1153018270221000752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 1071946878650187812) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140077751713934) (lf 107214866874426) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 783718701655769128) (lf 103916399665309) (lf 103916399665309)) (node (lf 8121016361) (lf 999877188910170120) (lf 8121016361) (lf 8121016361)) (node (lf 3195173) (lf 1071977664975962180) (lf 3195173) (lf 3195173))) (node (node (lf 89462576903014139050622984) (lf 1144039662764933220) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953940565910645915652) (lf 1008911877164236864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056437) (lf 1071986461069115400) (lf 2056437) (lf 2056437)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 4094042157) (lf 756688309945958424) (lf 4094042157) (lf 4094042157)) (node (lf 5302181903) (lf 1117018059967430756) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 8781388847497343172622) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938927759) (lf 1143997877564981272) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783081) (lf 1117019161089736806) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 792714901700608020) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719069) (lf 8707854076080038838292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1270046982769172498) (lf 1008913530458210348) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 8120639513) (lf 864790094971142196) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 122057803939908) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124410592) (lf 999895880608284720) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274378863047984037892) (lf 1144019867797536832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 6641611587432091074604) (lf 4362592303) (lf 4362592303)) (node (lf 68726792429613) (lf 1062934181702746120) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408183) (lf 9445795936206219739228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3309953) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 756691608480841758) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933395) (lf 98416222961672) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 999877188910612494) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 125357413072996) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 9150296712871999160344) (lf 417811) (lf 417811)) (node (lf 1567305453124927572) (lf 1112519960179884058) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 70927023726687) (lf 84667093516314) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572230805) (lf 107214061568046) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341787) (lf 1135032460892930148) (lf 4228341787) (lf 4228341787)) (node (lf 6778560549) (lf 135805524607046) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 9445795912016963928112) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 1026938375871692886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592317) (lf 8412670155297269645356) (lf 4362592317) (lf 4362592317)) (node (lf 62129856897071) (lf 1062946276330831880) (lf 62129856897071) (lf 62129856897071)) (lf 3195205))) (node (node (node (lf 1105927) (lf 107215269789760) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 864785696119324716) (lf 4228243471) (lf 4228243471)) (node (lf 134705007206549) (lf 122052099334152) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615723) (lf 6051225691885624573972) (lf 8389615723) (lf 8389615723))) (node (node (lf 99516339658901) (lf 1008913529518686238) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 9150593950447406153752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701855) (lf 98418102403120) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 8707655926492527198244) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 1116991672963498036) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 864777997390446622) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808136231) (lf 1153051255569743923) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277077) (lf 8781650081564498575420) (lf 3277077) (lf 3277077))) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151800) (lf 9371954891426951331886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584210993) (lf 120952453644296) (lf 7584210993) (lf 7584210993)) (lf 3391829))) (node (node (node (lf 1171595) (lf 139651064135806) (lf 1171595) (lf 1171595)) (node (lf 35737416622125) (lf 1035930178541109306) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843413) (lf 738668407637180430) (lf 1843413) (lf 1843413)) (node (lf 68727731888189) (lf 8781442893991406600212) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10268893319) (lf 1026927928699289640) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 92369446633512) (lf 1564823) (lf 1564823)) (node (lf 9371954918370892693662) (lf 999902477677985843) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 1062939679261245476) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092313) (lf 954868683447631936) (lf 6510092313) (lf 6510092313)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121098281) (lf 693635708220506120) (lf 8121098281) (lf 8121098281)) (node (lf 3424553) (lf 1153043558988234820) (lf 3424553) (lf 3424553))) (node (node (lf 828759099802173604) (lf 1117019164512288870) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 745551) (lf 1116998268758130752) (lf 745551) (lf 745551)) (node (lf 2056439) (lf 666610814739972110) (lf 2056439) (lf 2056439)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 83572548304920) (lf 7315234853) (lf 7315234853)) (node (lf 12322920488879339913230) (lf 1144040757645934694) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852433461) (lf 8117360104038119899150) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 92369446854696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390276241) (lf 139647641436272) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 999897533499818004) (lf 14832853203) (lf 14832853203)) (node (lf 141304224522429) (lf 9445795896623801139220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10404369013426501148690) (lf 94567329038380) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622837) (lf 1008908581582143546) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 130849266237491) (lf 7181492323) (lf 7181492323)) (node (lf 1157563659344150720) (lf 990888681219342384) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 99517413499043) (lf 1008922877850550356) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 9150368781461153497132) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314358828) (lf 90164517175304) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359035) (lf 9445804944504986124382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 10470162571) (lf 1089541) (lf 1089541)) (node (lf 103365905588388) (lf 774711504548495400) (lf 103365905588388) (lf 103365905588388)) (node (lf 51132995625029) (lf 135800021008392) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 990869989521670158) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 136349911965816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 6420241640352802766872) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 98417297096740) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711701987074490430) (lf 990876586591436826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120956816408724) (lf 1144021519413788718) (lf 120956816408724) (lf 120956816408724)) (node (lf 855787295844221082) (lf 138548935098480) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134156258156770) (lf 140746079264838) (lf 134156258156770) (lf 134156258156770)) (node (lf 3260685) (lf 1062952873400762428) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113757855876) (lf 1117010364661170262) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 9150593961442522431532) (lf 70922862567473) (lf 70922862567473)) (node (lf 110620845065368920025317422) (lf 103358791122952) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 123154966773827) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 95667176210478) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 129754385448968) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114833147) (lf 9445426601454356086804) (lf 17114833147) (lf 17114833147))) (node (node (lf 6641530511650192507012) (lf 1134993976845107230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 810734804814692382) (lf 516147) (lf 516147)) (node (lf 69825364353055) (lf 135801497763888) (lf 69825364353055) (lf 69825364353055)) (node (lf 70927023841345) (lf 8191201135623248773156) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 864793392365174842) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658630518499585720364) (lf 6420241649148895789096) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 135255434215590) (lf 666610811518697480) (lf 135255434215590) (lf 135255434215590)) (node (lf 3162395) (lf 9445804925813288452156) (lf 3162395) (lf 3162395))) (node (node (lf 3288670247) (lf 1035953271707844708) (lf 3288670247) (lf 3288670247)) (node (lf 1597507) (lf 9298023803242437673012) (lf 1597507) (lf 1597507)) (node (lf 70926084186161) (lf 140746078863368) (lf 70926084186161) (lf 70926084186161)) (lf 3408215))) (node (node (node (lf 2195500) (lf 864774700667502616) (lf 2195500) (lf 2195500)) (node (lf 62126769446959) (lf 1008911879311720512) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745049) (lf 98415820701710) (lf 1745049) (lf 1745049)) (node (lf 68726792364093) (lf 9445579723841686962196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429708439) (lf 107213658914856) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 810742501396086828) (lf 2023575) (lf 2023575)) (node (lf 6510338141) (lf 1071960077420576828) (lf 6510338141) (lf 6510338141)) (node (lf 70926084087873) (lf 9445723847825856102436) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 158336117375000) (lf 1008911878976176192) (lf 158336117375000) (lf 158336117375000)) (node (lf 106115557073053) (lf 8486511172588747358248) (lf 106115557073053) (lf 106115557073053)) (node (lf 909419) (lf 990873288056143880) (lf 909419) (lf 909419)) (node (lf 3359023) (lf 999920069864292422) (lf 3359023) (lf 3359023))) (node (node (lf 101166882300068) (lf 136352529055856) (lf 101166882300068) (lf 101166882300068)) (node (lf 1695939) (lf 9372062987713613070400) (lf 1695939) (lf 1695939)) (node (lf 2056419) (lf 8707529813608332689422) (lf 2056419) (lf 2056419)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 102265051545658) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 9372081032898448162936) (lf 16040845519) (lf 16040845519)) (node (lf 16712114357) (lf 9445525677347623534606) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879456911) (lf 102265051504698) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 864776900563173400) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16846151899) (lf 1112519959777230868) (lf 16846151899) (lf 16846151899)) (node (lf 139104127525053) (lf 9445471640749164757018) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008776339) (lf 1135001673426501676) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 105563586166848) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 140754065293380) (lf 15504007331) (lf 15504007331)) (node (lf 3416479) (lf 1153018270220599344) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 116557561593940) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 1062939679260966920) (lf 139104127590573) (lf 139104127590573)) (lf 3309885))) (node (node (node (lf 4630585349) (lf 107213659177000) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877965025444) (lf 1008898685172187176) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544308438262509879316) (lf 98418102239240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 1152999578522927118) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 139648446849150) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 783709905562746904) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520916) (lf 999897534573559844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304358887615) (lf 1153006175592693786) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 1144052854287220860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 1071977669606621276) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211535) (lf 999902477678067772) (lf 3211535) (lf 3211535))) (node (node (lf 11342766243) (lf 1026943869671735392) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241712) (lf 1116987273641852972) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1144045712696983758) (lf 1071960072789655560) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 9664593987) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 1008905282241953844) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 135805658841096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114816747) (lf 8191093040436098662420) (lf 17114816747) (lf 17114816747))) (node (node (lf 7822230220957683957892) (lf 878297596123529256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 86871888494622) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 1112518862144634928) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023743073) (lf 90164651655204) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 999886538786652302) (lf 1008913531397734458) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187765) (lf 8486276985408123666472) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121016421) (lf 846754799297871880) (lf 8121016421) (lf 8121016421)) (node (lf 3326235) (lf 130849266253892) (lf 3326235) (lf 3326235))) (node (node (lf 2751766537) (lf 1117018065000661092) (lf 2751766537) (lf 2751766537)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 1007699) (lf 1153042459476590600) (lf 1007699) (lf 1007699)) (lf 3195229))) (node (node (node (lf 43433863667727) (lf 1026904287253135384) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446953) (lf 1144019868133081152) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950489) (lf 990869989521514510) (lf 16711950489) (lf 16711950489)) (node (lf 114852565098911132447113276) (lf 1062930883168206868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910025) (lf 1135014319756378152) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 94568469889068) (lf 3825639465) (lf 3825639465)) (node (lf 15101321437) (lf 1153057306910392380) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 846773491667009584) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15235063971) (lf 1035935129564659776) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 8486529186987256873000) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726115) (lf 1153002877057400840) (lf 15906726115) (lf 15906726115)) (node (lf 3211569) (lf 1062971565098647622) (lf 3211569) (lf 3211569))) (node (node (lf 7181131823) (lf 139651063988336) (lf 7181131823) (lf 7181131823)) (node (lf 1794243) (lf 1035951067114553440) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 693632412504244238) (lf 1859763) (lf 1859763)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (node (lf 1342130966965370914) (lf 1144052853146370172) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1053962173398139018) (lf 9372063005305799114848) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8121131093) (lf 8117306060842591354894) (lf 8121131093) (lf 8121131093))) (node (node (lf 87420906365063) (lf 1116976279800709144) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524526761) (lf 125353990160484) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869907) (lf 1071955127135223822) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180221) (lf 1062930883168223252) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416393365) (lf 864785695783780396) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 1116988375569465390) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 120952453627955) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 9445579739234849751088) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894308389) (lf 1116999922857476160) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 1116985074618597416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68727060930661) (lf 84667093172232) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506485) (lf 1153052355081388102) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 4094009381) (lf 10470162544) (lf 4094009381) (lf 4094009381)) (node (lf 1843345) (lf 135805658841139) (lf 1843345) (lf 1843345)) (node (lf 16443547829) (lf 9445579720543152078862) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 123155772432480) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 6198817661073102192664) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 999897533902471194) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 9445525683944693301274) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8043618171440365453450) (lf 1026916381881040942) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624193466427) (lf 1144037461124431968) (lf 67624193466427) (lf 67624193466427)) (node (lf 7315693637) (lf 129749620408371) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8781650074967428808752) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1008923973604081750) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 8486367059599694495788) (lf 17114325167) (lf 17114325167)) (node (lf 138554371768492) (lf 96761721257992) (lf 138554371768492) (lf 138554371768492)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 107214464483380) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1134999474738790440) (lf 7449485359) (lf 7449485359)) (node (lf 16443482325) (lf 4698038280) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284664) (lf 9445732842930482954254) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 954849991749959710) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 9150395792063801491480) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 846773490995847216) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 792723698934480932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112399) (lf 1035935128759353396) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504365) (lf 7084333437505344225310) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927751) (lf 1071978769118249054) (lf 7449927751) (lf 7449927751)) (node (lf 3391763) (lf 8781641074365243818044) (lf 3391763) (lf 3391763))) (node (node (lf 15503515811) (lf 1117015862219309152) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 8486511175887282241582) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584211053) (lf 129749620391944) (lf 7584211053) (lf 7584211053)) (lf 3342667))) (node (node (node (lf 1188972292462395396) (lf 138551552508028) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176731410574) (lf 864793392700719162) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 2040023) (lf 666610813599121422) (lf 2040023) (lf 2040023)) (node (lf 9372081034554964132026) (lf 8117360107336654782484) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838725143) (lf 1008898684836642856) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 1008898685977493544) (lf 1466535) (lf 1466535)) (node (lf 8265145767599913156766) (lf 103366106054716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 1153011673150816292) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4362330137) (lf 1116994971498381370) (lf 4362330137) (lf 4362330137)) (node (lf 139100906021045) (lf 8264952085320225423400) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121098341) (lf 1062927584632881160) (lf 8121098341) (lf 8121098341)) (node (lf 3227941) (lf 1153042459476590660) (lf 3227941) (lf 3227941))) (node (node (lf 97318121824421) (lf 126453166243942) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512300269574) (lf 9150593972437638709312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007267) (lf 1153051255569743880) (lf 2007267) (lf 2007267)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 401453) (lf 810731505474502680) (lf 401453) (lf 401453)) (node (lf 7449862223) (lf 1135032458745348196) (lf 7449862223) (lf 7449862223)) (node (lf 8389566517) (lf 9445471634152094990350) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524493969) (lf 1135033559599251558) (lf 97318524493969) (lf 97318524493969)) (node (lf 6107586587) (lf 806241100255068180) (lf 6107586587) (lf 6107586587)) (node (lf 141304224719037) (lf 9445723839029763080212) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1270064574955216914) (lf 1026915282369413164) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12953526453) (lf 98966516400180) (lf 12953526453) (lf 12953526453)) (node (lf 2105569) (lf 122053777408068) (lf 2105569) (lf 2105569)) (node (lf 1157564759124410560) (lf 1062946276330995760) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88255274414894044026257412) (lf 1144021520621748288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 13429734148749317144620) (lf 1071941381091704840) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424567) (lf 9445804943405474496604) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 125353654517827) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 864777999537930270) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 84665818103816) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 1062927584633323534) (lf 1040503) (lf 1040503))) (node (node (lf 10403094675) (lf 126456924700774) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 6346436649659320827928) (lf 1482931) (lf 1482931)) (node (lf 1567320846489067610) (lf 792723697793630244) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 115457138711704186634747998) (lf 999883785980379162) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 8254873627) (lf 126454307094630) (lf 8254873627) (lf 8254873627)) (node (lf 59930162274341) (lf 130853897093190) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178765) (lf 103358791188540) (lf 3178765) (lf 3178765))) (node (node (lf 8412490009117514285188) (lf 1035945575126450262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 8412679162496524402732) (lf 4362592305) (lf 4362592305)) (node (lf 69826572574767) (lf 1071953475719790600) (lf 69826572574767) (lf 69826572574767)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 116561319952468) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 94567664582700) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 122057803939848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 693635711039127572) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190661) (lf 1026907585788018718) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1035911484695953432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451415) (lf 135801497747504) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841401) (lf 9445525689442251440164) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 1135006071473012788) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 1008893185466564638) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526567) (lf 1153051255569834092) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375385) (lf 9445732868219250393148) (lf 3375385) (lf 3375385))) (node (node (lf 8486285992611741450374) (lf 1144037459983581280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 1116988373153480750) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 70926084202545) (lf 122052099489800) (lf 70926084202545) (lf 70926084202545)) (lf 3424597))) (node (node (node (lf 1269899) (lf 107212853936152) (lf 1269899) (lf 1269899)) (node (lf 62125695688749) (lf 102264245977146) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711950549) (lf 806234502782550030) (lf 16711950549) (lf 16711950549)) (node (lf 70926889492573) (lf 9445525680646158417940) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546515) (lf 1035920282600914984) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 1116985077034582056) (lf 2023615) (lf 2023615)) (node (lf 9371950412022486253726) (lf 1062952874139287612) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926621089889) (lf 1071946878650204196) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 158333969612824) (lf 954870336271843392) (lf 158333969612824) (lf 158333969612824)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 792714901499052040) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1071986461069115460) (lf 3162411) (lf 3162411))) (node (node (lf 96768366002340) (lf 1135033563021803622) (lf 96768366002340) (lf 96768366002340)) (node (lf 876623) (lf 1135012667536048192) (lf 876623) (lf 876623)) (node (lf 2023651) (lf 666610814874189838) (lf 2023651) (lf 2023651)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 499757) (lf 1116976280136253464) (lf 499757) (lf 499757)) (node (lf 1827023) (lf 1135043453861691504) (lf 1827023) (lf 1827023)) (node (lf 16980582645) (lf 8191147080333092323342) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 107213659275304) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751766673) (lf 1144050654458658936) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846135515) (lf 1062947928283119636) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 738675005847797786) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102815008792731) (lf 107213927350316) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 102265051283514) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 130853897093188) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 999895880608301104) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 1026937272601968724) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575611) (lf 6862999537914772619308) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639781) (lf 90164651393032) (lf 139104127639781) (lf 139104127639781)) (node (lf 3391803) (lf 9445804952201567518828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 13087506576) (lf 73733) (lf 73733)) (node (lf 129754184655012) (lf 783718703803252776) (lf 129754184655012) (lf 129754184655012)) (node (lf 64327672045637) (lf 90163376324616) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089207) (lf 999877188910628878) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 136352529350776) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7084324427007554584600) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 98417297113124) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985967) (lf 999883785980395546) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 120958896808090) (lf 878304193998700596) (lf 120958896808090) (lf 120958896808090)) (node (lf 1126004373065261234) (lf 139648446742640) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099008066820260004) (lf 140754065293382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293453) (lf 1071960072789721148) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1135024763170685014) (lf 1368103) (lf 1368103)) (node (lf 8657575997) (lf 9371954890327439704108) (lf 8657575997) (lf 8657575997)) (node (lf 140203773485231) (lf 990895278289027080) (lf 140203773485231) (lf 140203773485231)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 125353990381668) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 1116988374764159022) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 129750358917128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 738671707312914452) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822122132367603810436) (lf 1144001176099864606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417831) (lf 864778000343236638) (lf 417831) (lf 417831)) (node (lf 105784551419033653416149022) (lf 990888681219186736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808625) (lf 8707709969688055742500) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900736126696767532) (lf 7084324435803647606824) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 135255904018598) (lf 693632409685573640) (lf 135255904018598) (lf 135255904018598)) (node (lf 3195163) (lf 120952453644356) (lf 3195163) (lf 3195163))) (node (node (lf 2751782921) (lf 125353654616164) (lf 2751782921) (lf 2751782921)) (node (lf 565315) (lf 1008905280094470196) (lf 565315) (lf 565315)) (node (lf 8657969201) (lf 999920069864292360) (lf 8657969201) (lf 8657969201)) (lf 3490135))) (node (node (node (lf 17985536004) (lf 963853892469833752) (lf 17985536004) (lf 17985536004)) (node (lf 35737416605737) (lf 105562780860480) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711852185) (lf 135799216046094) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419804) (lf 81368558632980) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 1116985075893731368) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 837764099160358956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 1153024867290284083) (lf 8657838175) (lf 8657838175)) (node (lf 116061638501487749844697152) (lf 9445795905419894161444) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 1335331) (lf 1008913531800387648) (lf 1335331) (lf 1335331)) (node (lf 139101174472877) (lf 1008898683024703528) (lf 139101174472877) (lf 139101174472877)) (node (lf 876643) (lf 999880487445102600) (lf 876643) (lf 876643)) (node (lf 3408175) (lf 1062970465587003462) (lf 3408175) (lf 3408175))) (node (node (lf 3959808045) (lf 138547794247792) (lf 3959808045) (lf 3959808045)) (node (lf 1794255) (lf 9372081002112122585152) (lf 1794255) (lf 1794255)) (node (lf 2056403) (lf 8781316789903305113614) (lf 2056403) (lf 2056403)) (lf 3211631)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 105563586428992) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 16576307208) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 846754799835119630) (lf 16980549861) (lf 16980549861))) (node (node (lf 11812348046) (lf 105563586388032) (lf 11812348046) (lf 11812348046)) (node (lf 864788446912544912) (lf 1008892088639291416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070875) (lf 738675004706947098) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131228) (lf 792718201376342042) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120409073901723) (lf 1135014320024813612) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 1135012669683630144) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 120958292295750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3449251) (lf 8707854091473201627184) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 116561319690324) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 138554371817700) (lf 1071946878649925640) (lf 138554371817700) (lf 138554371817700)) (lf 3350935))) (node (node (node (lf 172037) (lf 94567664803884) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1026913083681701928) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 135801497583624) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515448) (lf 8707854072781503954958) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981059645083369476) (lf 139651064234110) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 9150368770466037219352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008927827197329564) (lf 1062939679261089828) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304358756543) (lf 8707854079378573721626) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2080595983) (lf 1008905281906409524) (lf 2080595983) (lf 2080595983)) (node (lf 1548349) (lf 6420223629252828135454) (lf 1548349) (lf 1548349)) (node (lf 134156258156708) (lf 1112519964609069148) (lf 134156258156708) (lf 134156258156708)) (node (lf 3244303) (lf 1062952873400778812) (lf 3244303) (lf 3244303))) (node (node (lf 11745435815) (lf 1026943873429831776) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 1144008871808729132) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144045712696983726) (lf 1153024867290284040) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 13087408240) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 1035926880006225972) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761493) (lf 140746078707720) (lf 1761493) (lf 1761493)) (node (lf 17114816731) (lf 8707601874500905631764) (lf 17114816731) (lf 17114816731))) (node (node (lf 7822230220957885309060) (lf 878304193193394216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 1134993977985957918) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 1071953475719815216) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023743041) (lf 990882084149559332) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 999903581552459926) (lf 1026922978950807610) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187757) (lf 774711502401011752) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040425) (lf 78069889089544) (lf 6913040425) (lf 6913040425)) (node (lf 3211553) (lf 140746078863428) (lf 3211553) (lf 3211553))) (node (node (lf 3825606697) (lf 1135032459752079460) (lf 3825606697) (lf 3825606697)) (node (lf 1459221260487139394) (lf 954868681635692608) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1007667) (lf 1062971565098647560) (lf 1007667) (lf 1007667)) (lf 3277149))) (node (node (node (lf 1215997190170861574) (lf 1026927927625547800) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11215908654132681343016) (lf 1035951069262037088) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2039961) (lf 999897533097164814) (lf 2039961) (lf 2039961)) (node (lf 141304224768237) (lf 1071938082557165588) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1677893641) (lf 1144006673658003496) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 1135001674567352364) (lf 3825639449) (lf 3825639449)) (node (lf 15101321437) (lf 4698177587) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969569) (lf 8117414165925346115632) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15235080355) (lf 105562445316160) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971869) (lf 1026913081534218280) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 738675003700232200) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 1071978764487606342) (lf 3309873) (lf 3309873))) (node (node (lf 1342104577880981538) (lf 1135043454868357240) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925315) (lf 1117015860944175200) (lf 1925315) (lf 1925315)) (node (lf 1728691) (lf 8707556835206096961550) (lf 1728691) (lf 1728691)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p28024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e31b900e8e3b02dc7ff88ff064221dc4a682fd054e01bc0148027002e11b423a845f138e221c06a89b5026e18cc072833f12720de41ba836113fe24640d589670c1e060c15f87830e3a1d4408184f912e23a6a49cc46d12713ffe47f832110ee253417e806f004e005c7ff89ff201a036c06e847b026e0de449c500d80de401e09a88b49fff25344d08615054e01bc0138017116a04d409b80b701b60cfc23d8469057e271c4da8787095610ac39087d10879396e0b889558e62205c3af4939a01227ca444c3a9111121de190806f116a24e409a8939064222d443b806f0266264c1bf837108f613f44ff8985110e1b54501899d00de01b41d4816092730c8445a80cd110e25540988509138e24e4728c16d130924e64e3830f079a0e6c49c49558642255445a49a38c461a8a4aac06f12aa04da4cec16711a5264e201806f026a04cc1bf84bc92db142425f495b8a1212f24aac37106fe253e4c289ff0dd627ca4a4c5170a6924fe1cb833490ef11b443b493982d2234a444c06f00da03d48034877864227cc4e38629055e1ba436e900913fe280c18783730caa0b4422486a286430c8423c8725127e18d443b8647063624e437a894890ef185c4a786e912911f4e31a86191f5e0b7c32347258c6a187418a8646864311e401482b7002e18d419086470c3206c430d86170c0623fc43b89550e4a268c374899c8e4b23fc43b86350642191c30186190c2e186c01482b7002e06c44aa872513be1ba44eb4725880612f423f818705fa0adc013801701b61c9444486e911051c96153863301ca02e41608e5b0f0213cc39287d292ab100c25e801705fa0adc1538633004e264c4de89cb0856061c23f80db10f202e41608e5b1cae1e0433585231001231e40e8750864323fc15b88770c66114431a840307f601bc0368027002e0b6c16e82e10636190c190847908e6036c463895b12da25d443a8615017203947ff895520362634806896d0c2a25d4201806f097a26242558e5112e30cb44b8501b8c660e444b84fff80de0cf432d866113121b4c4c6495b88a200ac013840308620b8416e82db0c663ffc072816d1326185405c901d0bea406c4ad865b200a272c36a89cea0371854319901aa03b01bc19e895b20370e2c4b848018e4a20042f047d38fa63e7a7ffc40307f601bc0368ffe918f21dc228840308e611e4190831b05c20b7447f82fd0c6a0fec037806d2036231c7ffcfff10f21b84446900d8caa403436348c785ba0bf446380e5054e18cc037842b0c2a02e4081874f0ea21c9438e87d30f061f347cf82bf087a0cfc1a084f30a7e256a80dc63312da25d443a842b0c2a02e407281030e9e1d44392871d0fa61f347cf84f3087940664d88750a02f05b44de4faf8a2e15524dbc7a3136320743c149a78cc21b1a463c2e105ba01bc036816702b6231a4b8c2fd054e07740eb8faf05811e2e392878b05b121de23c863512e2191c190831b08ce21da3b6c8110ed925c62338617136e11e44d386e9136121de4b8887702da269a47fc8ff11ed3ed62158fb51f3d23fe4798635202e239c281901911c20c6c32385e50c2e3fa447d86d111fd406631a86eb0dbe23ec47f86170caa191c16e86c6a02f18d437a86e911c223ec18d87ff8c2e191a3f4c7e90ffb1ffc3fe500f873a195480786c6a02b0de409b50138bf20bda808c6550c01403e20183fb00de01b40158029003e005c27380e902b540360ad84e6a017195434f82310d4540264c286f5138d1d4e3908752a00f138c0b25005856218dc3308600a007093c6e942cf855e0b3a169c2af05a540060148017036206bc1be82389fff21e444486ed10e93ff610d85730b213fee41387d29ff31954362426784363672132c26505d6099a7facff501793fde0bd81ce9feb1ec43a6c7f90e993fce24c81228d530ac419b85ed05ed0b3615782cc8d4b1aa42f286a49fe30ac432d833a8a7f0ac419a45398c72071c28e855287a714e42f3853e879f0f4c16e83ce9fdf2fac60186f1180d3fb65f68c170daa30627f5c6250a693fa6381839d0d8d3f9e18e81f287830f1c1e082f68fdf1fbc3d7c80b0f5d1de612882d90ef220443c74fe59406271c37089849fc71aec28385c3080213920fac1c30aad07be0f782df03e903a607580e909ce100c0194fe180da025a7efc1cb0a2e154a7eec0731fb70a047ecc731102e1df27e9c5d31fa53f5e40a876e9fab0f5c293803d07c51c6603987330e321ebc1f14fd38a4e163a7e8c30f07993f3e03a84af1f9b1cd47e5c7f90fbd1dce01d81dd00cd1c6e38d87729f9315ec2034fc780920f5c1f1818f1f8b1ecc3b4c7e70ed13f0e2bd85a08ee3205c3b84fc18492020a7dfc49f080d3e8e0208fa300e53ef602a80669f7715d412382009f7301240ed852d03193ede22b8fb58bc21f547d9c81d10051ede40a87b69f6317242c74faf85b21e04413878a9f5b1dbc40a872e9f57016404140cb875219540654fa98e5e1cee40a873a9f4f20543aa4fa58fe61f9c39b4fa3831a1d9e399880b0ecd3e8620d80969f3f10ac22b40cb8c6e137c37d86c68187030c06580329f3b10742e24c118c72070c17b41a38842026a0c9c193034600ca5c3c6370b7215660e58558970b2e1c608856917092e1e2ad855f170d3e6e17d834107792f3e13d826d179d3e6617d8305158d) (q (ReplayFast.packedGroup 6 0x1eec405873e910701b404f48539d4e01b409f8e1c8f2b086c271c40d00b201d4074cfa90101007e037802b0052005c00f83fb00da1e540ae84e30752056c074885302da20c23cac83902d6214a3c2c8110f0911c64138794863b070c2aa42fd85fa0c74443897f111211bc23889f311061b6c4fd80cb02ce2342444c31d05fa222425c88b0911301bc444813505fa11ec47f4889863a22c2443c91d11611e0e1cc8888863b0bb418e831705fa24743c1839d07a221de14c88348f070bb418e82fd12c6247445a86d711790c763c182fd05da258c4c286d7131a0c7430f856712f10c7632a863710ee0b7418e86c709fa2454485487788da11ec43b84fd11fe242a43bc46d0056009c20184630862195431b84050d8e21dc17282eb0c02145c49884b9113d1e0e17e82ed0de21e0c31b8655129a11b423d888712ea1b1c1d4899c92eb01bc27e88ff200d24c632a86a30d3e1684119900b03d921de32a8637080a0fec498485b870204da3c1c6df0de20bb44b18a0285fb0bb417e896310ed0bf63c1837911620bb418b82fd0c3e0c843c1837910b522260df828d04c1216e45386ef11690bf63c182ed06ee005c1b9802903660c5c44481ed0532216c17e87ff8c6a1ffa17ec2fd10c1222620283fb05d60bcc0df81c30b823fe444487ff13e6280c36e89c692cf1104300478385da1e0c4b1c635129b0c7c3ff49318d8e219444cc3a70b8121de44c89c310ee27ca44cd00911321bbc4ba478385da253449889c70dba1e0c501493185da222444c86ef126225d24a6c2ed138627cc379888912fe24c618b839d0799226637886f3138521e617582dd03e51e0e4f99009062e0e741e5829910c1191e31a831f0c8d0c8631a864685fb1bbc42942ed85da21e437986d90dde0c8449882fd12fe1e0c4fd4879864224c417e82ed113221e43c1c4690f052266176893112990c86176893106411e261d188988e471c8c3c442bf854e0afa498c47b05f9219631b86550d8512ee40e87cc85fb0bb425d82fd10ca281c37189fa90cb0bb417e86d70d9e27da17ec2ed05fa12ec432891d117a1b5c458491d89722472495c2af06e60c3c31182d0923b01bc80a488d8c723eba432c4bb05fa0bb4432888d122b11b447fc06f004e005c06b80db06fe04da446c865111a242a470c50302b9223603781350db622f2432c06f00da13f425c815d113e1b6c446816711ad12ee17e82ed0c6e12ec32a88e109fa12e44738fe910ca227c37888fe91c30bb417e84bb0a062382485c06f026a227a47fc1671105238632a86371fd21b1c1d183a711fe238437888f291ff242c30f869f0b3a2454378896311fe24aa48ac56d12fd242e2b6856b13ad219646186f111a112ee17e88650a1212ea47fc1f71229219617687218e421b9c371897e8e4327dc378898889770bb439084bb123a1b8c48a44bb873a0bb447f84bb10ca01b4148890787a20b7c13048ff85fa109c1ce889911f707dc42448e780de01b426f815c913301bc158866106791c86390837505da22e437188b08e430bb439088fb0dc623ca390c72105d9219649586e312611c860378137120d12ee43286e310b50bf617684bb0e42239c17e890b10f219544a683770d4a1a8c31189671131239e17686ef0db227ec17682fd11ce0bb43778721097601bc48a8377132604e4458472185da1c84473894c901f204440748e791fe0bb2390c2ed0e420bf617e86e30dde272a390c2ed09761c841bc88e7120f15b445848e785da239c37788f28e43082439086ef0dca1b6448345b98b7209a24c9c027002e195435186210c46036a483c40513f627dc35286550b4221d630f86a28e43239c2b689c289770bb431e8403004e005c25d84bf09021c8409880db10ea0c3c1e6839d1113241c43cc9cf0dae270a43ac9b510ea26d443c8975139e22240b388ca920f1bbc36c89fa8e430bb425d8403097a12fc037872102660de41c089068e430bb431e84bb0902100c25e84bf00de04cc4c983790d3a26d439088758de621d44c6888902d2230a390c2090052005c0d5872111cd12ee1768449097526d636c86db12e924fe03782b1127d268632a86a092cf0a5c42948998052005c11a859d03611c7e157830f05a112ee03784bb02661c7c37788b08e3f01bc09988a689770c8425d869d112a1c7c45386f3113e0ddc44c4907920e1bcc485471f8e3e0dcc47f894d92ea1bc44e148ff8dde21de379897e8e3f0824014801703561c7a390c56b07a626f238fc56b07a622aa190c32111ce1b9447d471d9362203233ec90b0dca2472190c56d05fb27dc37289c285db01bc014801711fe0c8443b894d054e0bf438e84a705da1c8428489c71342112425d813313fe0cfc30786ed130a0dd41b089190356259c0c1864f057a1e1438f881f0cfa16142c683d313b526864e38887080601bc013801701b612f409983791ca125c6224895a8e431c74390840308f611d425e472186421c74176806f00da12e44e3872106f226147f2816b11a624e607583a902b51c86190871d05da12e44e38877129a01bc0998ff1020e259c3908341130a0f341ce89f30dba280a390c32100de0bb447f8877129a1c7409980b70976268430a84a705fa0a9c15f87870e421f4421e842b08d226d2176c321116905861cd815a82bb057417681608e3b0c84037871d200d) (ReplayFast.packedGroup 6 0x1fac3e847e5903a200a38bc81d0e2d1f2640e881a8f2f20743cb4415904e10523bac8270ee91f163f3882c8f3b1f9c3ce47bb90161eea3a4c8150e91004e40a80128f8720543f245e1901217823e0c8070bc11e4640285e0882b1f2420a43f38f8a0fca3c6c7c307e51d263e083f285b31e4416c47478f1a0b62055c74901551c5e3a380aa80271c5c009505580de01b40ae4ff987ae149c01e858e9f5710347d5431d8c720c727efc6371ff13e8631c8fde83eb18e40fa412580de0492090c06f0241049e0378126825301bc094409380da024a0d1c06d0345026e036809a8d8718dc3614f99860e3e6219ec2b106790cee158833a8d9718dc36546c58c6e1b12091c06f024510c61ed84308d9318dc36440b5856a02d2168c2af05a1155631c85548ab318e42ac45518c7215422a9c6390aa5155e31c85568a3f0f7428f409980da026204ac06d012925360368fa088bb18ec22e40978842025a2f9c5f312990bb636682ec922b029448a8076a0a71eb4394503b892e40ea824c3d72091414612982f68ff71f9c3fd504f84b61702826c04b035d412e1ec904984363fa2297c043045214bc38c47ef843601da2c7c3e30fde163a396c79f0e591fce39880708b2b01c439b87e70fe6086c2ca50478a1a10a2822c675095d410e02a8906a08314143894fb385b217847d9878c836b08e40d6c1b5003606b204bc06d00be097404b503f861e0c6406a503d829e0bda81dc4950c011e4e16c87a90f251a9e38886a70e251d5e40b8756a07300b406d5037862e0f2281ac2390369409e036849f02aa409a819c1e100d140c63948731902e1cc2817c19d03dd40b61ed8406a0573cc43378f38a01700dc8044985a01601c23fcc06f13091f7e3ef87f90f6140a60308032a04f048c0108094a04b197c3635023806e07840398fd9050924c601b8930a0433f64141501f8d7a097c2e1501d83c228ea19cc2b107420ce280dc3ed0ce6405627c84aea01f0ac419c500d8c023f1c1ee8406a0171cc440b8729201307847de480390061782803c113001a08127ffc0eb074a056a7f9c023035d3fa602185270e3101ae2138a7680d301ac00080689fcb1cd43b08174817f02fc3a5c80b0e951d563aa88150f553f760df8262866f0ac419b49938d76264a7e3c5830b0218027d7c3b302e53e9600a8023047206ba751c30f0791231e0d882c305ed1f3646387cc9d3703fc01c80a50175394601784069c3b03ec06b4a078d76170a353c6170d4d280e32d833693ff101c4fdc3dd0c0127de18c83c8939f13cc25749cb862e0f2a4e3c2c301b526de1f6824c936b141c21447f18fe20d5c3cdc7f90f35269e19483568e731e7c39c468f87da1a3a3b0c7f90ec126763be82828edf1dbc40a877a8fbb205c3ee49938a0a13aa4c6c4930d761404275498980de02bc7f94985815e127c0914975806e01ca277c63b0c6e13ba4a7c63b0c6e13924a6c2e70bfa154a498c0710e5e1cc440a88170eaa1ca4087800700cd241e01b806691ff035c1b880da8eb31fe43ac468f86520442341c6830d1e180247dc22511a9239e33a822b0b2223867d2807491af0ad4159803291ab01c47d2859091a707640c548d18fce1fcc2c848cb806e07847ee477f8fce1dfa461c04311fd227e01f8070910701dc7d2858e89db1f9c3f944e989da0fdc274486987f2100427348538c6e0e8c4d346c78c6e1b1a428c0af0065212e18f81f290930abc066831305a10cd615883348e431c844a748458a5a3f1a41ac1791f451f1e3e383f2866b0e8419a48318e66019c395c80b0e551e3e13081cb0b791abe357878f107e1c24425478f907e1e3c3578507079e212441a478f906201bc036815d10a51abe357883e85fb1b3417e46af908a21a43c78869003e214420183fb09d61abc46588c30dc2235a434c50f107d21864db82be90a320fc473883110a21bec28388538d5e2352428c83f11ce1e3e418884b0f1e2352425c2fd003d210e037806d073603d40ad4831906220fa0b0c40300de0fec03684eb09ca116c0b0483f87f601b441cc09f085120c63c78830906b220c421883506ea0d8447d883e906320e400f88451062230c46886d10dc6235c469839d06360f42424c06d0732241a41cc8450a0e1abc213883886630aa4198484580de01b447048318a1e007c37586d51062239c4fd48318a1e007c375878f11a1209641388248f1f140c357c06f00da1abc751813f1c2d1abe037806d028205246fd44dd891a0534087401f803e1aba126c0a5021d092e45e8072803f109c0368e1d19ca338c03788531072007c44f8843049a092c127883511ce057443484c709ba1ad442888251056209c40887a10f1e24c409a88491062039416c830d05fe21843928844909301bc03680eb019a056c42283a1073621247cd884a9263214c41c801f00de01b427e815c8f5b205c3d6489f90a620e4037806d113d214e03788528d5f007c0368e1d00de3a9c09f809f1071007e036806f1106007c425839b07a20b840ad401f910601b470e883500de05742638ce51d4e100c1fd801f10d213941c780f502b60e841d2884910860cbc194824f03ee1abc783883f104a0dec41388450f423e6a48ec72f00e12456087890b9f4e1cba47fc07107c222f639c879f0f69227e1d2826105e2056a444c3d9081a01641f48081110f))) (q (q (ReplayFast.packedGroup 6 0x3a28d3c35906ae0bec16051a5827a139a8d1c48b021d46867e684aca33f01641f4519d844a01d2259cfcb0965466e02c83e6849b122c126519987c2465e3ef84aca32b15cc102519380aa0f9a8c8c04300e1463e0e88906a31b10847f0518b8436286a8c4c585046d406616090190205461e39281aa824b127c09251858066235c0e282f68cb3195c32c8406872b0e543585183802a008c0d94883808214a444151818caa1bec34f517f8ca20cc28bec3710799192e32586b0a2f70dfc42451798c4621228bbc57b0b4545d632a86c6939f12144e75173892610742035171884217028b7c073001242b28b6c5291f45453e1ec914e9f3b1aec7ce516b87521b2a8b4c4312171451e2859146a2cf15bc33485a2a2cb10c485d516387f221a643484e507521b128b0c0fd08ad457e2bd859ea14315ec8508406a237446c7f4515d880216828adc401097d4566280906ca2af00e419751558882111c85d506d883a41b2835d06b0e4d454e10d8074a173169c2d086572171454611f80989f533ea448a514fa0ae15c41f947178e2e1d1a8a6c6bb09d1452e0ee82131f45452602a90e5806e43928a3c6910979451639d877aa28710440a480848b1f0f5c29385d30b1d450624f8162a27f15ec2e1513d891a435c3a287c68ff305543fc512b8c4e44aa89dc179031944e605682f6a1e708fc87951378cb6403a89ac0fb01b53f167e2818ca26700cc06381b29fa708447e950b1881642c2898c72d00cd44be0ab8094a25b001c03148138f26204a3ddc059081a02021f9c7bb07e5387601e83e100ca10cc70e50f1900243c2895c1a7059d44a62b982009f83104c7e051278872422c3ef907aa24b09247d591238e7e1eec82b51218e76447e1278faa840f15d4103474d8f621ed43a6872d017a001c032511d814a43a21d1c66107461b1288dc3a1024d422e023908aa233015401c832f222f1c9c88ac7b720ad444e2069111827e281a887c4fd097944362908fa29f6315c47d849ff8d0a42ec4ff510b881e1d227e9c5731fa5414604a90511fc1442618982d0a20f05a405e510584ba097c17b5103888a42ea880c72f0f6e1cdc38d905700123eea87fc49309fa12fa87ec15702b20bda828c3a520a141ee27a907aa1f704b40578126a1f3101c0938663066d43de39490f58e623f8a879c13d013543c640c8678a1df01c4399872b219543b601b80710e661ebc7ea4199833200ca875c781057943a60a0848d021d439e28584bca1cb426419749c7820e271a81ec05d00be0bda248c1532079123e2478491087a12ee3e887c088af10ac22b843d09761f52243c04f00ce0194027840d0102050c08090d7081a3eac1f380810372051c0b487930fb2115c401848709591d06245813f0e82043a871c023036143867e38fbea1bf041c08282f6a1bb15cc10d82051f5a01d286dc73b21af104486b49b7827e26dc04050d9814a02f286bc149010142861ee90a0a1ab116421850d380b2103409f90d181023ea403850cf8af63efe0378fbea19b0e843f350cb83ba3ef2864c04f00c9431e85e8070865f03fc032432d865a0cbc7d950c58e9a1cd2861c21d00e520d610e81db10694306021821d217f14b403990bd917a0f8a85dc57f217315f430050ab808609148558faaa16f06ac0d7853305a142d61f4823f0a821702859d03b0c0215fc20350b18aea1e3284dd09b201542be0588430a09b41341684887881a151c12780df87d2221c7d540d981be006406c50ada062241a855c73d0e6242a61078072a14f00dc0ee907320a6241a84fc5330a62427a852c6850c01428e2cb8406a1371ca4398909aa143167c816c6970d0a40ec8168600a13f40ec26084bf0d0a259a84ec39f0fcd425684a900aa137083c4ba5099a06201c284bc57b045e168284ad03112e9424e21c88c2a1231ccc3958064902f205c397508f8d22167a40dc7370e5e1c6c39d881aa11b01040bc80771f5a3eea845c43907c1422632f86caa10f1cbc03b50858e2a1c4c841c6550d95420612385cd119524562098914a0af102c82b507f87f2168283ec48b022541ee24284aca0f31ed483bc73900e141d63db87aaa0e714b41f150718e563ef23f9c7f30f7141be31086a2a0d341a4126506d8d76139219cc665067141ae39d80808e831d643a08080a0d31d5482d506782f208027dfc41d1f7d419633785d50b21418e365870ea0c315a4033505f8916044282ec03f00ed416e21c83e4a0b31aec38850578a8e0fa2813c3e9203f16d43fd87bc9fd302bc0914fe3806e01c27cfc5730e913e6e2468810940f013c0404a03844a25d24c6c42101312456027824f010520b60278082904f13ac26ec66107460cda0a6c14d09ba207600380809037020c0048200902f1cec1228faa902b0914041471980861c62408c03f1229202e1eb8fe8901310747f1452f87ae14ba403c421203d201620e8a0687c30f5c1f043e587ae0f921efc3d707bd0f8e1eb83e288af18cc22b48038c663e7a31fc62d0c7d1ace31786b28d6b18bc35a46b18c5e1ac21f5c3d907d50fa61ec83e885770a9c15d42bd854e0af2160c2a705810f9e1ec83e68fd70e2c7cd47e78562280a3e7c41f204d1ea620e898c81571ea4055479190221e423cfc8110f9d1d763cf875c8e8b1e7c3a2478d902e1e323b2c8170ec91f5e3f587d68fa3) (ReplayFast.packedGroup 6 0x1ec4bc807d852e215a03dc07b07160e3c912407b802e243c03d894311560dec76d804102f201f2198c73700e501ee1358017121e01bc17d83bd0f4211c403d8eab11560da41c0895f0662277a03dc26b05f60ef43d187c90f4e1ff43d08775104a11c43d2876d0f0a005c487806d10ae0a5414588eb124e275c0dc836500f6389c12882310b8e392a1b2c0370082079203dc24f105e01dc397814d0d6a278c3c4895f00f61762014c8eb13ae007e2b6872513b5005e10484050b4208240148017042648b40d981af0436083c10b801f1ea6215c455828f06ca249c917c1f712bd48b610d8ef68ecf0d043b3522b8c1e0afa914c3810972489e0378137115548964af878913c50e563d08825072a1ac449385a904c9488e18792218c460b3a3b3c34f12be1d9c4ef521f819a04ca90ec06f016e04cc4554fff80de01b47ff50738c1241ca1cac5af0dbe19441ca43318c9e0cc290dc3a70d9148661cf85c280f715cc10d80730e6e1cbc2768fa70b26193c30783310cf60afc245824d014a01ea90bc029002e485c11681b2a42f00a400b81b31ca206c2074c0e91fc51d9e037836b1fe107ee7eb8fa7040607fc1f8800d022501f60398767031d01ee03d807d002607ec3a4467d86de0dcc33e410f8916043c4858074908722542b688b4880701bc036815d08060fec42187090dfa1392134c2f104d1034e201806f026604dc06984bc8d6719443595215806e013c909d0f700cd484629090c6a41f194426686b2a41b15a486340e3862a0b42040c0e3010147ce18a861d059d246620690b48cfb19f448c479b865201dc1ac879b0e6921161098844810303848f983ed0101482e2028311033608ec16786270c46167a38fc62901a61c7a904c6930b45481e0fe8748a40b1cac03152038462168a900c06f026547fe34e85a29173002c04148a3914612ac45c51fd850a3f6403a51fb8c32191a8fcc375079d47de02090c2a3eb1a6c30051458926105c8a244b1857e185430784b0a3e7029c070810e9d2b014474a51f180a203f4031514589fe13aa40ac815228a0a028f0c6011f8e0f748b9515189160ca48f0800d22a147be1d98174a3c70ed48f151ed848a0a02166c313059947ae24591e082870ffc019405780ae050c040518d84b646328f4c2171e69479e87a873c9fe700547f951e58076432a80fc40b203e474a28bc5170aa1445e02a91171f79478e3398356a3c30ca408951df82561fe28eecfcd00e93e662ba8f98a3b714cc2988600a3b3107c04a4b9d82922e720a3c147140d2a8603784a306662a828cdc40d233542d602c873b0f6e42d404151d789ea121482251519f4e3f5c08881ff027a45428d2c04307c1466e3db873b00b2466c04084512349475602790a6a3a701541f451d1844a01ca83bc4af0fc741dc3f151cf816610c28e4c90b00e1468634985a6a1c70f0c0f482a2a17f468403a50998926451a073c0e7100541ce180863ea0730bc40f94f998d5a16ca4e5c29913953cb602a80649d2b014c3c54e51852a08e26a7c52d218d3536016801b01b52f66025903903652d9e215843c958f0c641e64aa19ca2049a0dac50903690ae600a90e2836b1a6c346861f0d2e188c84c82b9036a379c07d8f53239200dc03b87330e562a84552c41b085106d607d8f531bce00dc8e480770e661cac0da8aa1a192392a0dac0371ea6472403b87330e560274796806903b206d477b471d8e3a0b0215cc6970d1a188431182b901b23a5484c861f0c2e379c07f8a9b154215ac5524ab1852e0f3a15cc6970d1a426434d8f530c46187c15c8ef71ee201248e490be94271ccc3d78813809241ca15cc4b509721a5c3468a13213235346a7869b1ea6188c310861f0c2e19a430181ad1ee2082402180770e6e1ccc3ce874b239a3a5415c835b1f320ecc1d68f2d05162d9c5588ac701762aec0dc863f0146204a5b3c16d16ce2f5c2b68bd8a39b012c06d832f805a06c215cc1ad0412010c03b87350ec21ccc39587370f3a1c6c7a980b702660ae41ab8323065e06c40168129027a05bc05c91b2865f00640948de7027a03fc0b742b98572010c0d682091a9a353c1a083b3075a379c1978009009e0144029820503fe15d43bc4a138d2e1a346f3868d0d2e187c84c91cd1d2a185c07f8a17141a15ac50951cd8d1a188434b86230d3603640968f711d86010c038872f0e661cec7d387af1bce473406d804b20e63bda8e6cf53004202848748f932396392c20f8095027a0ca408651cb827e281c1f6810ea393082411381ad1ded426634686972132379a8e3c34314b54716206919aa1333dc401e909903a200f403380551f09470e0e88068a373089c03b506b8c0e18fa5d5c4df07521b225d1cba31c06149c7054ba38a5a14a47174b9f845e45da5cec04f20d6019a5ccc0a5007e46e40894b97972e2eac5ce834117452e5e5cb8b9f06922e625cbc345069e2e5a8e0c04300e528fe51f856d150d46fe027805518f146f634a84c4a377076c5bf414d9f4e1cec208814ca0a7414c7de50c78086431a078c0f1006546e63ac873500ed46de39185e0a36b10042cf4b2f8aca2cba8d9c0430497092c1f051b188020fdc8d7c6390c6e16f28d6c04f00cd46ae02580d48e330f5c38c48d787fa100c174806111ad46a62938529196944e602580d901ae0abc89c40e9809e)) (q (ReplayFast.packedGroup 6 0x8ac03a48d785ce235a67ec30f22f933ee12d917099f30f5c84940ab855a02aa67bc04720b5311e206919e949f126c86a49fb86e6488a4f1c62322f5277e34e85a693b71a7490149d785520aac2ba820493a714b4469c04311a526f682681ac9357335c4cbc22100e61cdc3ce878e931315d448749798aea257e03989439f5a081249cc52d119d249e2ba871b121d233e0218227119e01ca487c2a90556085c102490b8a420f8a475c0eb02c502fe02182ad054e02fc8c848d3a1860874467c7370ed21e9a26bc48509ad207e02183d7055a0aac40f48ab8d8e170a44cc3d7105e01640278c468f1f08843c7487d8c4e14d242bd191121620fe15682a920f920be15682ab0086207a414c8990b79207e009880f8e5e46423fec043055a0a9c44f8439017d1e9e15582a70082063a05fc0bf0e651e961eb88c28f470ab415380ff01751e86096898886631c6c198479f85560a9c469479785560a9c020818a8f1f0aa415383b306a91e26249910e8eeb126409784c28edb15ec2e0476780b2449237dc8bd20b91ace02190a8836b06d46df4657a06201a231fc0c5006516ee21991b28b6f013c86b41b5836a16dc7a9430b890a12ba0dac5bb1e7200f43148edb0c7e14840da80730e5e1cec48a8e2721023c1c117809d0b4e16843598a4f0cae1a8c2b3861714a10c1e12388ca836b18fc2908f390c523b6c2dd85750b0a0f5c67e8cf90412169c37d8e27009e0c1c209830b122a43940da8f4f0e7a1cfc73a90b9227a1eb4395804b01623aac38fc12d1c391bee31f85210412169c2d0865707f2083c7838f390c523b6c1eb809d08521acc7a4906f0d46424c3118e7508f62f62359c63f0a4216841fc86b18a1210a231fd0c71e7118a60bc852d22951716112880a8b773d5479c803d20f216ea2dfc3db13f516ee2db8f530af63ce401e83e30a42168410480730e661cac79c803d1e86402c8658f07212e3b6a2dcc7391fc516de8768f3889cf157c8e94487809e455a238c0ff21b1100e48c8726877b436c3974395a3ce435a1c8c037201640c48e8436b87b21214204874886cb17040b083a90b06137c363430b860e43dc1854339823e0ce2186cfc507c50c1e7a48fe30e661cac183430b89fe124c01b804f22ae39d422484bf025a3aac8698f42860f3f8c39a8fcb0e5e1edc39d803719ee33ec2438f4284df44c43da4269882e10a2132c485221505961b5909c82c317141fc85be81a702bc090407d88b6139a03dc5b70b76101a014c62901a2442200fc0cd2401005e03780170d9a007c4ef8029067e3fc44af807b121e0d0c1a38979128622ac383807d0e3e45e44ed882b132e21f4407830d20d501ee014833f003e277c00b86cd00f625e438389d713b601f4415880f0ada23ac9059073128501f6037801f13be00a419f8ff100fa257a03dc01f13be00a419f806f1fe2257c1a08943115645e443e9017003e277c91488aa8053007c4ef80170d9a01b403d897901a605844f187890df2257c4ed89d700520c1c3d2880f0c7e18242b68561128623ac4e9837d0386243c0fb8927074e16e20b0c01f13be034c0b0895f06da22aa0b0c07b12f20e3c00b80d30d9a01bc03680290ca21e84238882522fe1acc35884c70b5205844938141119e0e94134816482c3194400b86cd00f625e41c780d300521e8441286b10b5e275a069c01f13be005c0b080d313c61bec41f40d382c201ec4bc806f003e277c7f8895f0716005c366806d0ca2275c132839501a509964eb816100f625e400f89df002e09ec48782390d22489a0b0c07b12f209ac06987a1104a1e94407806f003e277c7f8895f0716005c36692270d1a142c4de816113c61be44ed89d7060e18fc30486070ada250c4cb88eb062211241684161802e1b3435984c7099a4154467407b803e277c00b806d0e121bf44de89e300f6257c1c8826500fa100c0b08829119e1e5c266917f027e388a132c017003e277c38483c5107d01ee03783631fe100a601489bd04ca007c4ef807b1156249c1c0826d121d099600f89df002e1b343f5894306fe22aa069c06f003e277c7f8895f002e1b341c583bd060e0c144ed847f10f901f600f89df002e1b3438486fd080626f44f188cf0722483a00fc0170d9a007c03e89790e021c0c4ed89bd13ae18140698265103e203c3cf863f061a0c2c2b0887d11d6274c0e1847508d23f9c4cb89ab078a48742558b6681a719a400f801700fa25e4381878912be0cfc1a4894301a622aa132c01f002e01f44bc870113b618144eb878912be193c366806f0cf619e4253858b1156243c1ba813680fb00a44de807d02da21f203ec029137a007c037806d02d624e4467407b82da05ac43e8fff119d007e00f8669002e1c44014c50f002d007e014801f124d00a61cc80290522215a014c40507f601b43c78264803f19a420289d70b3e007c01486af04de243c11c8375115500a600b8293078a243c49f922e803f005c47582730d5e0f1449f895f03ee01f200bc01705fa277c00f89e30d9e1b4c4ed84791379007e00b82ed003e0c5c1ce83d1002e0bb400f829910ad007e00b82fd13be25e437589d6802f005c036809f10ad005e00b890f005208bc4eb8857052a485c00f88ea8053005c487807b06ca25e43b38943067e005c487920b00510d9600b807d80fa243a03dc017121e) (ReplayFast.packedGroup 6 0x1dee1d98329050607ec3bd48d38d5a2fc2467c0af025646aa0c9c49f0325226612385b490af0e6c1e4411d874204740af485187760a12423c845097e1a6c81d484589821314223903a8ffb126487d47c989f21e9e1db81728353095c04c839b053d06660d481988f3f0abc15981b28f2f07a416181ac816704a415a80b321751e3e09d8193026d1dde7e680768eab017489746fb891612ba33bc4010b45177e02f90508bb7095c04c445b8872465c845433180860ca44bc430d8426085c76c42d7a1161d5412642d58df6422a07cc05d02ae116c056810501f10ab6296817900910aae2cf840109790a96246874884a30b145ec81ad01f6470a0ffc4850aea442a05dc0ff22ae001c05d41978e661cac39787b70812139c821411580aa415a089c48d0282044205fc2b50562049a048c115017e024410488990556010c089807318e61cdc11987691f7231b208ac899017e0244638822f18da08c449c8c72817f106c05f809104120ab415482ab00860f5c03987370e5e1ccc38d879d1f4e004c3d7804d032e21140ff89d707e208fc04d813d022a0944485841b00da1e3c1528c23194633cc24c90a084a30aa40cb884507e20244104804300e61cbc7d382ad07ae0aac009804d08361cdc38d81ff047e026c09e81150ed208cc1288c2f0f3e327a128ca6d017d065e02182ab0122082403987370f3a1c6c05f84a71132177c16b82d50bb60aa41538585061a07fc4eb895f04a21ddc3e48196861b1c6c3b4820905520aac11882330d3a32bc10287a70ade14842cf419786b20d541db8676817f02fc135804307ae0aac1568091041201cc3978013009a1f0c39b879d0e36106c1548197061a215c4228fbb03fe0fbc1f8856f047e026c09e878f19460554679879719d9065e05f804307ae0aac1568091041201cc3978013009a1cd43b087c30e6e1c6c3b4841b055208cc0cb8857108a3eec0ff83ef07e215bc11f809b027a0cc40aa8a6b0f3e30ba198c23f06621e7c6618cbb0f2f13d43fe85c2866330dc626879709ea09c40b9419791a602fe02183d705560ab4048820900e61cbc009804d0e6e1e7438d841b00da226415482a7017e0cc44af83590cd219cc4a188cf046a243c671804b131207fc66f823f0b86167c40386b7032e069c19b893710a2211a4a1c04307ae0aac1568091041201cc3978013009a1cdc38d82a9013a250c4a6495f80860f5c15582ad01220824039872f00260134663822f013a46344af48d393a632e23fec6ab09b10cc63ce871b0412177c16b82d50bb60aa415582a70b0a33ac1ac8355131207fc1db82510cee1f243bb40bf812208c411990c70a5a32ba048c89906620244638811318e61ff405f8c7c8ffb2264198809118e2044c63982a710ae1ff46358c670256083c5308af5058a31b4469852114bd044e0218996817f024444c833118e20ab415480430d3a02fc63580710e5e3e9c08940bf8eea10cc22480bf18cd29be010809494d732e442b8c9e86630cc49088a6a93bf140c27543318122277c1988cc694db1a74097849914d9277e90889de94db142426049df94d6277a089c11307e22112535c8450ade1682532c0af0256012c16280dc94c30aa41538af506ce2bda52fc5a50ade21124efc9df0122335c42388cf232204ac3fc873519b23f2c24284f51e7212ba4d5c3e3117a42a2487c56f121d250e11f81fe919f32343fe8cd6908f328442b8cd6908b0aa41558043041e250c85447b388021692186c043135633aa048c09111320c346398331866210c690885a08663010c2b782170662243a186d211113202444228c6d18420a942d385a10d321a7485d8c7d10ae1ff46358c67016604ac162804b235611d406e42538a8e407a103c01d006206aa0c9c0af025103ce31382ce812717942fa853a81230244152809d01e601b415482a70086233c1298521040e08fc14e829f03a2079c0d081e914c229641cb819305ee0174049420785520aac0218f4907c61ecc38d820684a70244152809d01e6233c2d3841b085216842be8253053a0a7c04c81e907361c241e642538552094c12b85530fce29bc535855b14d903ce12d84210af633ec8c685c3053a0a7c04c80f307520c5c6084193854a0a9c0f381a105ee211c079819281234844048419381de064a048c09d07ae0244417804d20fe0252048c5a70d0e1a4c152809d1f5a0c3414f82570d8a094c11f8edb03a21a648ae8043012210a42d0857d0aa6297c0f48cb308da298485c82f701de10c2530cc1f184e445c6124a5f854e3d0c0f8831114c2297c2d58a64861b0aa4153830c9f5b096c210857b19f6463414e829f013203cc18b83bf182132ce31d80f505ed0e1e1c28117070d233e02188ce924f195437e86a2919f257c10b8073119e1cdc4938cc292bf0aa4155804319e632cc2ba821312bd3d0e15482ab1986084c7a191909f330a7414f831703e130562a385cb0d5a30527aac61f0a753d4e1e182a2908b0aac15388449e9f484484b4f4985520aac0218cf3042e01cc7a1cfad03fd233e02180710e6e1e7415482a7044e233c1ac85211e7319a42d34f07858a06b276dc2a9054e0a8c186c36306e62962024c04906191e6e10b879a9d570bfc80c4e75808e41a25cec4111739389e2078f98910708a44414e23841e42323d1c0390f451e7e01d879e9b7f)))) (q (q (ReplayFast.packedGroup 6 0x148c395872f0f6e3e9c39d91b320920f5c027909d235a1c7c0f181d70abe311c41780811d723e9c39d9111027e1a3a040cea90102472c216848e84a3010c03987330f5e204c395872f0f6e1cec8d99049197d02ee82480491c4a20740218d6700e61cbc3998735218e3e9c3db872b0f5e3f2c5d180bb1c7e0b546fa804b04a237fc71c8055208604540cb855f1c92390c8e983eb0a06127c80d845120da392a128c10b23d604dc05080071c3902ee8248d67017637d487280551c7102ee82480491c4a431c2958ba30a5a148440e804300e61ccc395872f1f4e1cdc3ce91b30866359c05d90cd1bfd02ee05b8c81190a32ec1948e430f1219a43cd91a706ae0adc3c083b1075a3a543d840498176012440e9049008643ac03991b30e5e10cc39d8fa704a2407c8e190a10a1226da128d049203e35e205dc049045a207482480431ace01cc8d9873308661cac3a587af07c6148412880bb1be9382e1bd80da809320748248043009201cc8d9872f0e661cec3db872b0f5e204c65fccbf1b39012640e90490086359c7058ba303ba45bc02448c3842e467a1f7c3ef101d207640e90490086230c038872f0e76407c8e19135a142435c6ef83ef1ba1428602c8dd0936f435c4db8ddf1b1a124c89a501f808601c439787b7218e4124027921519df157c62390e51d0d230e461881d041241240218df5203e359a0f4c1e903ce0bda461c81d2092230c6778d4f1b3933be8ea804f21ca397a461cba3218d20768c2881d209243ac850804300e21ccc395872f0f6e1cec1eb88c32092013c864882f01ce085c79f448f99de3aa409f848f065a0442875d04900860f5c86380711186148439984330e5629948758d8d21a6374265fccbf008643240738eeca033112480c5185a092207410980431b3a431c03892150e5e157c3db8c471dd945f6224896c903b41246b3904907ae230c21990c70a424644399872b22fa0824128881c839346140e482f6a3af085c0da51c9a422169a8e1cd7919f23762850c2171b75207610b8e2487df105c27f90a085b30ca41f740e7808646b4184804f081a47148e987bb1f5618cc07281bb07260b6486b80e687df0fbc40e810ca00f42e4058916887df0fb41f79006939f08c42d3869921711dde02187770ce6273a8dec56f0b3d436e86d8480a0f313fc13447178aea41e20a3d111028e1c5a8cfc2131dad45a68ae9168a32f084c779517f8d3a16928bec2131c1545ee898829d05460e641e08ac6a2f30bdc89282a122e30e742e1514d84760a72892c25522493ee615a8fb8a29704ac7f45079808641e289ec3c5054544d609784bea2630abc15981aaa25f107c0aa8094a25304f43dd512584b20bda887cfab0b5a311a408c13f1021442e15b8358a213017c150839b118f012c611802300ba231a866c7a10ffa4334485471f815e1c7a87dc50f08513ce61578f38a1d708b412840bb81fe02ea80fc0ff113e431c39985210e561d2c05dc069203e02ea86dc45107d5421e3db872ea0bb07fc84348bda0ba22f467b4cad995632b417b50d588221d22865c72503610a6e116829aa18700b400d80dca143124c8cd509d92ea40c486450938c6a18dc389508d843625d27fcc5710b8e3fe283ec21b0e3141e6209906f849e206e40d80728d7b096435e816083f70ca40fd9086a0d71cc48c8506987ea10a282dc4bd12cf111c4b349438282250a80ac66f202930de8748141186d092e02184bd0866092a82ac499025e13026bdcd7b0872376a467c2c5119d242e096890aa0a701dc29090bca0a3076432b91f6861713d4185504d837e212a820c1310989407e0e882b70359406609891bc891f122c24750178086149c1f14cb987163eca056c0ad19713ffe33788d4938f012c4e342a588120a927fbc1e1222d3fc60218984932f265c39b4fdfa39243a27edc3bb02e93f161ee817d00653ee615780da9f6f14148a64b298ad62ca27d7c1cb0aad3eb624c81289e93187c29e4f439fb6474279cc30f05ed39d62458e749db7103c1524ed9807a3f540f0905299f7122c256c439095933ce16180d899db3c542a38f208b1f15cc108858e99d703944014cdf8dfa3f7a66cc3990795335e0ee913a8faf3a54875475f93ae1d7c3ab8cba81cf1f5c0734cc7886e10d47db474d807a03fc84584390e991dee123820d0b9a1dea659c39d0d911ec6032806701f607448e6468d888632ca340c6810d1a4782259d08b087212cc3d84cc38cc60cea230c4bd08c21c3265dc329022532e6057815e996702c45274caf86fa0362651c7e5048132860be851e993f11648364c8d86522c4a1dac68d0979088e1da822298e331c46c6469b8d363f1a25dc42b09762d9a63ec4930cd2443a639c1b1005a0372636c3b318d931c688e8dde98db091c106828298d700b40d94c6788563eca626c2c3239930de0b880a12269309e1bd81b0984b1dc48944c23855e0acc0d84c218d76410260fc56b15212bd65488a6f8aca2a2a535c2af056617ac2fe8535036129862a3889884870bac0af42418482090c3a34a5f8ae60a9208ec0ef0239275e0a08fae93a704c425f49978ff622624c4c39f04c522662ba889892f300b40d547f1883e055453781288447088c2ea86710fe216424afc25f02b2068a4a1c3bb09ee05ca49cc36b0fb6475a487c491011a3fda485c4990985) (q (ReplayFast.packedGroup 6 0x284c4164fed9b62452478e4f51888e1e220d1c25f03453d3618892209e8b0abc18882f697a30e9c841435386a60d2c5e84bd386860d441a68bd298373cfc7f68c1b17e13cfe355920a854b0f641524f35845a438a781c3d921613b5e057911a858318541604e73813a411a6ddc3c5226934b603790f8865b0aa41964cf1809644ca1f9c57507e604523dec1150a8e34b43de49859e6a3cfc6dd89851ea2045483587b8930b3cd47a689851e06027420d86b11e8a36ec79f8055245e33c48c6825b0132429c67c92291dae39cc399872b0f5e410c1f181d10a424422919c72b0f5e41841f152318cba101a90dcbab243602624c2cdbb245e261479f522f807a3cd27a6cf351b7600f479f80491e06402c39487311e9948a68c88f34a40b013c1ca4fa39f461ccc004920492ab25548c851218d6e16f27a6cf4d00e5037e02c86bb083a170c2de823f0a82037a7a6c21b041e3c0a7a5c3e30fbe12ba3b7c5cd0edd098641482609dab16f441490249b733b541078ed51b7248a44ba4f3d8776408a780c3bb036921462eb88509dab3b547804f3380e244843974ed59e66010c9178f4b00e2431c39785210f6e3cf46dc852d022a3b5484b8f4ca45f4124799522d883210a288ad1150f5548a6399872b20163cf2913c09d129941be10d906ea44b48947b885d71e1d48962e985d11e25488e8cd872e984f309c0d7521d874e1b1210ec21d044a3bca90bd1e104c5483e60d8fed183b306c60e520ba41e3fb460d920aa41f1b5c36f86d117e530763758c1c98371bc436d8c1aa4171b5c3678bee98371b9c60d4cd9851a0c5c66c43e580860f9403b5203889214244e95201813a10a24e9c499025a12fa3c7c45d090104963c781249313091c10791cb07764082280c04307ae122c280468189fe274a280c7491239118689781550fe2017c4c4809888b31404249906d0d7611643408460a3ef055427551f58d2645da832c22500ea1cdc39a84ed1f9641941f89014a3cf13fc249869d0262130228ec1c70a3a1552160c2ff01720b02603d1e723ea2f9c36f8c06a3eb1b7437a8bf4a3cf1bc437786d717d503b602582c5036503ae07580ed0129147e2be851e984b309439e50478836411a8f0cfe1074a02527edc69122ed28ee27c8fda946f290c51d8275146d472e1078074a3873ff446a87ed000a3f5c8ca51b9800a3eea8d3c22f0a75467e15982af009606c28a7c1dd229d46161078716a2ff15ec8b9513585620abc1189134948315842b68a40a2df076c61c514f83b630f28a0c69304691dbe7dd82470ede0a0289ec20f042632c23c2c785105544ee08c8136953b0ecc4844a7b953a05a458d4a5b94b6299c1a48a7a817f0b9417482b1056a04848a080bea26b1a4c1c24ca5842e1c5a58fc2b1056a04f409f8149194a2c7c6864861a26a313a3b6c25b08421db23f8c49f0fe11fae17d834110c21faa89ac13d163f127c0944b13963e0d24589510b825e442a888c0a50e81442e24c80be8663010c10b807706621cbc0068fa723d543ae06b831301b9417610b905c9db742e434b85a6801f3e9c76d800f21d142d62198a64a143146c2a9509d827a0d040b74d4da1be35323f7c72f0fdd421e09884c28a7301046ca41f583ea145c29c81ae93ff01b44ff43ad875a1ef2721ce4300e141d62e38590a0ab085c721897493ff107c27ec49309fa253c24984490d1a1e2434b89fe899f1cbc2678748878f0f1c38a501fa0ea045280dc1550135404e08a8869a10e3f8a1fcc3f909fa116443443e587ca1cca7aac69105553d4e2858691055645542cf4ea98d22169a721c72f0f6e0452713c789149e0542712c323025138760a08f9a9a5b1fec7134cef82aa064a65fc0550816453a64cc03b03ba445a62bc0730e661cac8f24ba383fe1f6c1854a07a17645fa4dbd131045e29aa461c521227520be0ff872e905b01048dc481d8aea1cdc397871b0f6e080400490568f37240c0c389108eab085c1098ed08e3f08c47a946959932325c17b468f883e1d52344c5ef0a7516ce1ee83ff0b463d542d043e58f5e0f92247c5a30b4e15f429d442d8c7612021d8c23122790eb63fd85b286ab11248a342d981d6057a128c69d20a907e634a905482a31a248fa41478252048c1b08369054504362f6901281cf086c46140bb8a0e09a2040c10d022200341f88204809302ec024881d2092010c039872f0e661edc39587af07c602040a380e72385051e040804300e61cbc39d9049226a010c03987330f5e0f8c395872f0f6e4124073c04f19de46b2040c04300e61ccc3d783e30a461cbc3db873b23661ce482483d704a202040738c5318ae376438b8de5083237442068059238a42d402b90d7198e15bc24487c681cf412402580b7008601cc39987af07c6148439a8fcb0e561cbc3db8fa70e7646cc21983d7009e42748d687b1105e039c0f181d7055e0adc16182cb1e7e0b6475c90d71efa3ddc6958d2d082e1a3424f8717086a3e0c7e3814720363e144c9880502a244920a3c0fd009e1cbc39d87370f3a010c1eb882d140e051c0b3801303f20d5216cc04f021604dc70e80a123950206128804b008601cc39b879d236610cc82480811b760b646c6812d015e1ff448580dd064619a488542d980e61cbc7d3873b0e6e1c6c09f82d88103012c05b804300e61ccc3d783e30a56) (ReplayFast.packedGroup 6 0x1314068810881830bcc2ef408b802e0dcc1b785a68053227c86280c0803f2cb459084ab1645005e189801f002e0bac1e4401788fe21dc33888490052487c18992211256007c35487091fce079c1cd819f018a11a42aa83cf09d217ec1ee85f50a361a44252808b0f22005a045c0cf0f82101c1fd808b00c1031601480c5243e0c4c910892b003e1c2406781e7200215547d28fc48e13068444681e68d531c241e742d195d22bbc2b38aec81a72ccc2b48b2a805300a406989e305a2047435442d1803e034c1e7850b0d51047624c84bc81a70474424839b0626034c168861d125621de0cf801f079e11ec3864869a256168a424c313003e0f22338c01f06260e641e441fb842e07ea079c39b02bd031618980c501e510960c886e30d9e2cda144c4130ae241ba0d3c6350c6e1c320ccc199205626120ccc6730ce23d8a0c8cb3516721b5c59e40e789f2335a00fc47f062604240cc801f052e064407380cd03ce0b2c06789490a3a06ba0ccc01f052e0644073802906260a2406280cd0596069c23d809d098a11a40cc8691158d0a26168892b0c4e169a0d3c01f0322039c01482af019e031406682cb052e0a442348425034e079c89f81f483cf079c1448aeb0ac22bb2144c56d165d079e5778b330ac62cc20ccc2af05de0bac8b48061111a066414441a78c6e249c2d1867722c9067e31b839d1e71007e0f380e703220a7400f81a7147e067a3e0c0c51f8a15521fdc061131a155a0f3c19f03220fec0f3856d14dd079e5208a428333079c3e0856111e623d40cc47c191e223bc43441e78ada15944f489e710d1067e0c8819f07f6079c23543fb873218e40e58f3883cf067c0c88313055e079c5228a91059f158c546428985120b3c2b188f711f20662167c9f313ea0662144c9eb13da06620f3c639224a3e820cfc11d14e2067c52881f714ad067e0c8801f01ce0c4c1578195034e005c4ee846b0c72311c19c863f0aaa155c0308581084245e200fc01f0323039c0c881e7033e0a641898109018a11ec834842907f6106c814401f81ce007c16782888d53033409d42cf8a420c4c14b8ff308d6192c084851d0c7d0a2600f852101ce0b3c0ca828908d618e43258c470c7e0ce479c806107361f02325c5210d52192a167c0e7059e012c62342cf81ce14840d7817b059e2b1c177917a8fcf04ec7d68132859f148415783c1059b18e423540f385a217a405a401f803e0b3a073c313059a03cc8f980cd01ce005c16780e7059a033443b4791819a0b3e45a856b1129039e18982cf0bce47cc07980e70f220c4c0f847918aaa11aa073c313059a033406280cf13f647cc07980e7038211ac19cc1c70671039e0738299106d039e23581cb07fe167c8a682970c961aa407389108d5315ac2b388f48c9723e44fa856913b904761898397023a28ac167446b8ea62e14606879118150ce60e6863e823b0e5c49f8313158e212432583390fce137419b810d0d52009408e85050e1a11ac20b84e48d53332449f8313072e0cdc08683c90bca0b4415785ed03d2198c2fa84dd0d5218fc0e783f50b861542665c5050e1933261898397066e179415783c90bda07a433185f50fce1aa414489bd15ff168c29a484994562122325caff072e192c7f4853e8c970fdc1fe864a95ff0c4c1cb82d11457179419b4a219456288c2558a2095f32bec57f84ab15f1311e1898108823b0e5c3548163023a017c019804b02111aa60bd86a890d30664079463f819e18fa0e0c1c1188d0b0e1618da28b4b160c20343e18ade1692161cefb07c20b0c6dc45b9a322065c86343e1a322431c0cb8efc85873bec6d1803d058610cc1f0854d8b721ed2161cda310d2368c77e811505863c1227ec40d238a037c228840120d90b0e6d18efb1dfa13f477f874d1cc2140c02a803d1996332485391910a9a3b1482490c70e662614290872b245a15ec3d8809f100a0b0c07c91048a9b010c8c890c719f21e9439787331cc210cc3db872b0f5e3bf46d18813032e3b146dc85030a9913f677d84fd2092261227ec41709fa452473044fd8d5e332427e47bd8b961ef2672c03d217a25d2671c57b012e096c3b6888d0132170c065859e954b02745524cd79fca3f8a0cdc19b1e99311e0de8032981319743614b83a13210cc3d24a1387ae07fa415c06d08423f22413c8271d9607846cc482783b607746d447f38076335a3e0c41b01311e462b18b808ea71d4c3c88b7f0aba2e0a3c8c56b0aca30223a9c56d0ac2159c5be464d8ac62a4a325c53f066e02bc2518d2c81533c740548f290a063c4c0218fed1cde01c439787330f6e1cac3d7881307c60f8476784331b6215362908055120e01943d8855f01f61c9486d4515893e064e0c9914b104d144e0ee921489af00dc3f98c46871f170c2de81cb0aa902a60548f1c83771cbc7f14145829a203a088c1411cb64642054c0a91e463c4c021840919ca338c8c8872f0e661cd43db87c306d61cac3b08fcb061641ec306864d086a04440a581451b6201548e9904300ca040428a81bb1f65044632684f5090a10247f68ce519c6135c26c817102e611541c783050aee1f043c887e50ea620ac3a381030c9615348e940a99fda39bc789804319ca338c25384490a12274c753848d232205047ef87a5218e1cbc0548611087a3e9c15287cb0222144c3298800905b))) (q (q (ReplayFast.packedGroup 6 0xb4e1b482d2951b0c5c14983c88983124c2604a8ba07a026a539c2ff245529c644b889b030e22b20e5c5bd0396170a537c6bb20da119c3894a6b8a3a15541ee803294c73e040a28ebc888b1114226900c94af1a441178f530b4619dc220c533217611048a34a51876647f2520c57b084246bc2df903b105528fe11985a69457010c8e84a078466281a510c2c52186278a50dcbff18021b9c5f243ad8d5a103c2a383ad0229211e29a846a908b2114423844102a12866107848e93f7382c06b49eb8942476a4f3c6870b45278e11980ec932f19fc34585be8d33151c4be46878d0e1a642df498d8b46168433485211e9524fe021869d23fe1fd62cf820920a51f763ee878d22ce12ba3f6c48521a91cfe1128fb10fda1fd439d87391f8200048e845df922a1d0c3fd873f006e013c2ba824f0826177c91985b49257136411f86ab0b85249e1ba83cc91ef105c24d840691e7265c85448ef8af6276a46bc04118ad22d60af83a902c2170c451c51b0aa9225620c8aa5013a338a201c0550806019a43bc5091549218610791b921512126021848b23310a767f0805d053a06a40f448219432289c13e8a1e902b0c6c19047c7873a40923e0c2c5009631ca3d8c60f069e0af23c8c42b017210fa18ac37f1345038e30e80e285a7045c19a40f78c3a0c5416940f181ee03c23b6c0e502051d4e1b691368cf7183415f87870e461f44411843d0bba19ea38bc00500ed1a5606b80db058a04da29bc66920ed108e8d3859e87f715d420587c6817714dc20b80bb08460fea29bc5370a0602ec824803d0bfa17ac15786950a6a34a402a9149214e325c8c887a519821ccc219872b0f611a562fe82e70aaa07ac01e8269154a46fc87290a7101e1a543b68717192232dc3a98d2e8edb07ac6378c69190e1d4e025857b0b820a3c4db47178e76434c2068083233608fc200849f0b8232aa34ad1bf0e761edc48a905718f114de2fe82e70aaa02ec82483d703d617e417283fb0a1e1424213846d08f211ec36385371a52348c68f8fe3218e1cbc314852103fe32dc84b8d2e8a6f00f417382e505b60ba48a485370e2e326c2de857b0d291c5e02a90a7055e0ad406d804b0b7232f21fdc03d03d60b9417482b1056a0fec6918aa500aa45240b18c7f214e32548698cbd194e012c46b812887f716e455291bf18f218a487285b7196e324402583fa817741240f585fd0176010c29082e718aa0f5c2aa8c490ea60f8c28185090f561c5c6278c4b0eda07fc62d40bb85b60b9c8248c5503d60acc15780bb03e208bc0d985a7009619a46168c490ea613c428484b318951d4e0f58aa50e2d02ee8248c5507ae07ac02180bb013a1c5c62440bb83d60b6c17385fd0bd61554235832108f211cc05d8dbb245a3d546278c4118b64174625471780860ac415a8c2921a6016461891910e5e1cec86b88610f751c2610987168d53246439746a78d761a9a33ec47308da1c5229bc547222e2a342b68a8a87f7013c39e873f0e621cac4ba89070412074489841eb987a07ac6588ccd0a6e323c8c887330e56334482190c703a20fea29bd14919a1033e17382db03e629aa030c5fd05ce0acc17482b50aaa018406785c0842b3cfc9078bf683d706042fe85eb0a7607ac2968ccc83d714dc66d914f05ce060416d81eb16fe30f410a82090fe61d8c7eb82350cfa167c2b7857b2142419c67085ad16f919f65bf85eb05b61a4c1bb832101522dac3788b808a6f06048c48215830217f42f582e705b607b433e8cdb0a6e14a48a7821516b519f60c0913d02f20b6c17381ed229e44345af82e70b422d6c2bd90a10ab62d722efc03d122a1cf439f87ad0e56177c1f143f387b2102c1f94671806e3fda303c1410d5a13dc5a9448f806e123c03945df8abe46b2297c24908262052247d03120850fee290919e872707848b7431394c60d04539401f872603843c540178626005c1b9836f003e189c08482c504510ce62e086c4859b0f6c260844e84cf199c2df4229891e0f4a10ec5a30a79067e3688b3a82870e6414883d081cf083c1098eca81a30e7436340c5873a1c041e8408b80b2415a00fc01f01a2311a014c03f0051007e23f801706e20dcc23d801f1442007c073801706260424162836f06e2031404582291435039e00b831302120b141b78371018a022c8c58ef2803f005c10e83bf078a11a423d80c501160dbc1ae8373067e0c4c14c8109016e0b1400f82cd1e72039c297819f02863bd20cfc33f06e60d741b7847b08d202dc297852908f63e340a1c67d08d6192c19c40e78626042400b82c5018a022c0cf401f802e0a641df83c5002e0dcc1b8801f06de2be40a1818506260424162808b075603ec0738f3904ce228c1fd84f91ded0fee2c4858d13f2305c19c875284cf335c13340e7998a039c61d421d802e0dbc1b8837307f6087423d820f15f1087600b831302120b1405b83fb08d211ec062808b06de0d741b9833f043a14bc0f7882716be159c5b0452f97762eb45d08bb917622ebc327860716ce1b9433d87d110410fee00b8373018a022c1b885df0a5e11ec1fd45df802e0c4c16281088a5f11ec297847b1e1e3c2c294801e8a5f14b400f852f1e3d0fee7658ecd003e149c763419f833e08a61149196833f086c779414395e22b9c2558ae4819f10140a140c58a12005c1b883730626) (ReplayFast.packedGroup 6 0x41ec6ee812f0a1221120b8c057102e05bc3e081b71bc631846328a71027a08240dc91c10e6a1d8400e802f08660cb46ee843909ea35f40c58170865b0f741ed81510ee906de02b881702de1f0426182090372470439987af0e56010c00e802f22923cb48d983e301f610cc4fd81971d2505be0b781b900ae08248d98433036e1dac05485c521823b0c1198e9c836f05bc261820903724704399872b0086015c00e802f22923cb472a818b81f627ea0b7c16f037208242dd416f8986205c10481b923821ccc395816f031606dc1fe896d00ae0ff41c0895a836f130c74791491bb9062e2538135114a20dc21c809d163235f20b7c4c3102e08240dc91c10e6a1d84399872b0e72010c02b833f07aa007401780b713f603ec796816f07ca22941c0837b06ea0da409889a5127a25bc4ac8c6518c6317c6ee860b05f60afc3f5848b09de041408389b102d6298c0878925014e09020b7c1b9008608248e087330e56130c00e802f00ae27ec07d8f2d07fa0f741ed816f18ca37746308151210d05be0dc804304124704399872b098603ec79688170e6a1d8439c8435086e13bc25581b90412470439c87350ec2205c26180430e661cac07d8f2d09de13c41fa83fd09ea378c4a7848b0e5e3e9c41f80b70e6e1c6c3b484ed00ae0cfc1ea802518c63184082810714c6026c913813d21fa02a482f810f02de06dc1dc800d014e0ebc3a389b1057e0cb42bb820104e209d40c58ffd1b4208cc6f34a6398c2298a277c48b01f60ff41ea802507ea05c4088813d0136378c2778c61020a041c531d10507f637a2126ccfb21b205a412647c182aa29c2261cd371a6608240dc91c10e5e3e9c02b83fd07ba0f6c8d984330f823dec0a8877509861e2475e81311f02447474547c1970a02a40dc80430412470439987af07c614848d984330e56015c018801d005e422c74589fb01f63754034905103a23bc461387c0902f205c71e820903724704399872b0086015c00e802f236610cc5318f7b05aa3a2c4fd80fb21923752531c209037246cc21988171c7a34dc699805707ba0f6c0a887750f12298a5c2c2090372470439987af17822eea40bc1b900ae205c1188048902f02a410481b923821ccc3d78057102e2e1411988131c1d2e160548817041206e48e087330f5e405c7254817841206e440b91c094e30ff45c2476b80ae08c40dc90491bcd06e6104807500ae3d7c0dc838d9ebe1ccc39580a92016372a0dcc209045a3b9c46b8dca80af0f7402b81b9071a1dac14385590d511dae01281b9244e0e3402b8bf704121dac6e58e331ee625d4397873b0f6e443a3b5c38d0372015c10483dd0aa21aa414a906908f21c642b3855b13d91aa61ee8c3b11e215a42b689d50ed627b21c6c1b900ae2fdc10483ff07ba00941fa8c3d1882489c2e0831d0aaa0b7c17583cd05420f7418e842714e2192c38c83ff07ea38cc354838c94e30f742aa82df063a0ffc1fe8031003a00bc239872508fe1f4c3ff80db036212f42cf813b009229c47734c4187ba0a2c12a90690aaa11e45d74c3d83720ffc1fa85410b820a1c0dc805718770f742b085630ab623e43b588ec981b15845dbc56311f12ebe1ff83f50b8227b414389238ada23c2462c3cd05be15523b5c61915dd06e602b8bf704120f3c05481b5076621340dc809e871b25d48e08dca83730ecc1ee81b903a2123c6e590c7063a07962ad897c83730ecc426842711c609cc491808d118a2edc0dc8dcb006e0154848897483734834471405797ee08245d780a9181a217c55882950516260c47a892d18762fdc10491c10e661ebc397873b03720e3418180a9187a318c62f8d6b081a015c3c5876b1026079261ec20923821ccc3d7804909ae204c1178e0e987738cc6e589750e5e1cec3dd85b702d63db428189c497ef08247af804300ee1ccc3d78bf717762ebc0544bbb9776303604e885e97ef08247af8043036a01dc39987af17820f3c05483b30e6e1dfc6ea8bf7181a08fc0f0827e981b0ecc1ff83dd07ea1704491827318170c7447145538386154a5fbc5cd1f0d2f061ee802507ea2eec04e894d012a4634834855917563e1c5dfc8590b5621b25ddcf5f0092204c1178ef0927725ec2c38982869324ec1a4895697732764476856d13b9240e4818909068e24ea481c3430682240a5dbc16902ce25da5dac56d10c52ec6438816d11d12ebe13581b5079e0ecc4c14ba187fe0fd45d044d7a42a135c2af90c6975b0ffc11889e6974346bc6a94b19a01602a22d2c61f0a69069620f806d093a16920cac195034a00ca589cb1306820d3c58c4b898a062a925c2c02f02460da40944b818af62dfe20c85c296fb08bc2d14b71a3f6461a5b5c20f21012d860f0921496bb083c0544b538aa22cf620c8b3b839622342de4b39883216f259acb8909922dc2596c49d23b52cae5958b2d176e1b5c5da4b319e2209147184b2f836a08840544b2d8dba1bbc5e04b2b977a2efc36c8bb2964713d483b4b2185d615544144af98aaa155c28d86c1083a170a578c0db13f647ca577c53b045e14d2297c5c9044a14bc12480011e850ef61de889e95d7102c8134ae98caa185c37c86a094e702e45394ae5875609f451b4ac78c3214d23e6c49f083e47da3b6c39b073202623a9c42b0eda1f3421f437d8e0e205208bc11707421d4a0cdc37d0335)) (q (ReplayFast.packedGroup 6 0xa6414882c7040e22b4771818311b6237c0fb88dc915b174448b864b93b216344fc438d8c962ee2163c3dd006200741e98535058e06aa0a1c3d102860e6c531838d1259213e1ee82df062e15544ac479b80c21e6c14c88b3112e158c2b4856d115e22b445b861912911e6e91288b2830b137c06841838f36060c0c289448c870ffc1ee85a30b3e08cc26143e588da267a1c6c09b1662093c1238e1086870edc1dd8efa83db0f74605897c836f0f744ea831d11d901860db806100ae0ffc1ee83f5109e07b42eb85cb199a3c441c6834305be0c6c32185550b7e16f44be86550dd627ba1c6c06100ae07b42eb8ccd109e06dc1ee88f9065a0e34343893d12460c7432583e512f5248e4f6856713a923e6030805703da175c2e58f1114c606dc1ee88f905be0c5c2aa892313d9298e1ff83dd07ea2c8247cc06107a107b60db806107ba27a418e855505be0bac1a1864b07ca0f444c141b791f229c45318057109e23e453885650a8201841ff83f5153a175c2b08ccd0d52261c4ee88290b820c5c1e581bf036e06740f64a9d80ae213c47c8a710aca150403089d913ea260c18b8b2f153a0b9c0f94b2f80ae0ffc1fa85a313f20674367809303da27f417581bf0671213e1ff83f5109d2a762ce89170c3e1a1c2df8cd90cb624b40fb89648acb30342b289f494e30d0c538831b1306158c47148f980ae2a7431a8725050e0d0c538864311f22bbc59785630dd623b42ce88fc965f2bbc4ec859d13f21bb458cc47913892bbe2ad855f11e92a761f28a638aba156c4fa43e58756018402b8a6307c929c618f834287cb0f6c4fa832d13ba175c1c6859d199a333c1f24a638756015c1ed863d0de21bcc36d832d13b227144fe859d0c6e19542d991db05ca140c36349fb8c6e19542df47b185f61ec217fc945133221fc4d682ff0ea5279e05c8e568ea702e43a949ab83ee25a24adc4ab115120fe1078f088f8334142a38d188d533c442a38f088d333cbc2a38f368987186429d40618f82018434c83dd0aa20ffc26185a10b3e20fc35489d90aba157c4fa896311e91aa62ad86a90ac2258c4ee483f87fe1f040308699098616842cf83dd0aa227a44ea86a90ace258c4f6469987ba154402b82db05ca339c6808d17079a0edc34c44c387fe015c030895b0b4616cc41f87c107b6476c49e84c2907f0f742a88d05107e3462261c05700c2256c2d984c312db00c400e8b70925f47ec0d544c387fe015c030895b0b46196c1ee8551098625b41c689e7125e1584502492f8dae26ac4b4828d03ee24ba4f3c9ed0dae27c24d5c6d7176d25b602b806112b6130c1ff85a30cb60f742a889f513d227f44b286db130607dc496828d0ac9256e1ee855115de167430c832d05261aa44acc9f513d215962b288f4884724b449786e31265018603083f507fe46bc1ee8725050e0d0c16f831f0c8615542df88f90b7a195421148f987ba0f6c103853b21710d0e1ff87ff064218642cf428785b617ac190406187ea0ffc8d787c100c215042e0904f0b7a13744ac85630ac2156c4ee88f912d20a1c3c1917712360d0c4c3495987ea01842a087c107fe16f426e904f0b8246bc4fa89650aba15944ec88f5050e1e0c8bb891713060d0e49e834319cd01861fa83ff235e1f0402b83dd00c227a418e85550c960b9c4ad4061912a1f041ee801d07ea256415782b105b60b941738ce700c215541e68c41120625824acc3f507fe46bc02b83dd13560c742aa864b05be0bac0e5896d12b227724d5c3f507fe46bc2de8baf22ee24f47e1496d80ae1b8c2b688ed127a23f24adc2df05d6072c4ec8959927a0f34196493d87fe0f7401583f5205a195443a47c180ae0ffc1fa87c1109f213c8d78d18909f341431c883f8a8e172c4f4481793de27b4373897c8f8308c400e85b3175a26dc6218d0103a21ed602a90ad1fc51dd632a838c865b0cb44fc89f50dce260a3b5c5bb1392273437189c48e5b22ec45986e3116d16ee2dd89f90dde28022ddc6e90dca27d22acc655071a27f436d89f489df250437089528987248448b86d712350e361c686df0de228121c6c98f0dae261a196c32d13161b8c4c3432d8de21bac50041b98de227220c5c8630dc6219a02bc38d1b960cb47b88d1d1a3606e402b83ff07ba0f6c0c581b50b42168c2d991db0caa085c5a98917091e10c62b189128317062c196838d1ee2347468d8bac83170e341968f711a3a346c02b83ff13ce062a1f2c5b30caa476a1eac0430a4226aa1c6c38d0152010c0dc805707fe0f542d085a30a420f8c3da87390e5a47048048b2f18ca318434343d5871a02a419681b91fe2379a1c6c32d07ba00941fa838d00920274913809510be463421485591f2e2eac5df438d837209ac05d838d07ca0154021805707fe168429083e30f561edc82b8ba107a90f961968c651bce0f565d691d6871b010c02b83ff071a012482985a0871b015c04e8840865b412410d81b91b96015401b832d00ae01cc420872f0e66109c04e873b0e562434719806502d21eea1b4c14921a10cb6054832d1b960e34501432d8b8a02a20dccf5f037241247c241b99ebe015c1ff8430836f0ffc4f34081865202020c5cb2f0152015c0da83cf153905c64ca8427109d05be4548427106d015e0db8057102e05bc3e082090372470439a8fcb07ba31946308de302e2) (ReplayFast.packedGroup 6 0xe741e883dd170e27b418b856482470e74330833d06c2048a196c4dd130a0d2c4b44189940a1b8c4fe415188f211fc239805702a21c944a086e91295054615b83730636015c0f6832d018a18d41ce83cd00c209ac05d8bad067e0ff400e802f097a036c1cb899510f6271405c83990cde22a4493836702a214f472f8189137d0e662e88e8c872f183c374899f110a12ac53980b90f0e1f442338b6713650dce093805706e625dc374898286e711e430d4367921a1ba448b432d93fa1ba44e841f7833a0f4a0f6c0570d5607b40fb8372854f0ffc1fe82ef072e099a0fbc6d70da228020f6c05708f207b436886d3138907b64fc86dd13990666153852d0a4646dc160412780ae049c23c805707560cb20c3c1f7131e1b744c1418383ee25da0a1c28713f5049e09389f90dea2732093c6eb0dda2712091c3fd005e049c429812281ef188c32d83670d4101860c3814300c2015c1ee80f70a6a187c19640f78306061c07b81ed03320e640a1805707ba00c400e81b1063a12dc37384310de60f7418e84b909de1dd225bc18703da06641cc8057096e12e42ac89c8896f061c3c14183830e060a232c3dd10f9061e07b8061006200740c390cb06ff0f7456341f783ee1bd436f89d0830f1c9402b81ed03a2061c8fd80f70302066425383990b1a1bac376894b138a276430987b1096e11943c3899f13661f44215843a82a300c400e892f036503de0cc839902a20dfc8f9813101ed0dfe0a8818383da06641cc814300c2015c196805709720dfc31189a1030505460a1805702a20cb40a881ed03320e6402b84b9037315640dc89c48ab31bd437989f489df15744e041838306274436d89c883071bcc3708a0482a307b40cc839900c2015c2ac84b90c2e060c0a88ae90c8e23a43708900830f0e640cc84b903da015c4b1818683ef27f437089c4830f23d437a88e882a318d40cc83dd07b60a1c0a841838ab2185c1cc8199097207dc29081ed00c2015c0c385f9196a1a841c08182830f185c31a83dd07b605442df8ae90cb613bc0c38ed106822574370896a8f2311cc25e455983320ff42398479097907de0f681990732018402b81f707ba12e42ac8f490eeb26fc37989dc8ab314f44df86f513b107de0f6805703ee278437589d883ef01841e941ed83320e640a1806100ae260c0f6898b065a050c02b89830dd211e44bb41ed87ba0f6c25c89770dba1bbc4c789870c6e2ba40a883811a26086c48441998732050c0308057006200740fb819913161a941bf838103da06ac0d9861f23f61a7c3ba898283db050c0cc898b00c21a941c08255121106660a1806103320f4c4bd89830ab615a40f641998ab2015c03081990e4a050c4c1806100620074912822d12da06ca0fbc1f70ab2015c37686eb1631156602b866902860cb20fbc3990286018402b8031003a07dc3c886a506fe0e043f081b30c3e156434f47e180c21a941c0805704aa246c37889168f2307dc3c1c1430c370cb402b443193c2157440b41f7873207dc218858d0c360dec8f9461b8b1a25443c8864700c214f44f0801d005e186c4d2847f11161e0c57880b90a5239f23c8c95100c214f44f088fd030e3b7c3c8805708fa13e44e6479188e61e0e445801d005e269457889e68a7b0f7429e458d80c20f74563818113c21c944a886130b1a273423789a508fa222c16087870fa211943c889b88b1b015c37a89f8886300c400e843112da1c940d9453d8c3214f2218c1f7123e018412a41f78732018402b86a503ee1b7c1bf83810062007430b844f0366095448b41f787320184352837f070200c400e8617089e06cc34f86551242254c21889e50b1207da227c3dd0a6910c630b80610d3e19544fe43998286018402b88a1073210c445b844f0dda1b8445d88bf0c2e195434f444f886222dc22787251135113e4548431116e0e640a188a100c2015c1ff801d07b60fd401782b70b1a21bc06a878311761a9430b844f0d3e46044528aa10cb622fc05c83830dbe39f473c8e4f0412122c25787e10ae623423c1c1431142015c37588b28b1b10c423e88b68863050c45080570de222ca1ccc1431142015c28488a90dea22ca1b9c9f513fa1b3c4fc43718db227d219cc21b041e3c3a149c3731fa1095610d8254840f0ffc1fa839922e107de0c48ee28317161c488418592361b8c48b414383ee06141bc8143106d0616103814300ae062c1ff843103ee16341b882070286018402b83dd004a0fd44fc89f5052606143678535058e02544fe85e5063a1e0c1ce8338830b07dc2c6837100ae081c3b5843100c20f744fc89f505261b3c29a89fd0bca0612429c4df10a5163602b82070e590a4e14989168863081c0fb805706ea0ddc39642078286081a149c9f913b200c400e81b30b1a09561098ee2840f11e483441f7828601841ee81f7040e41a412a831d052611e43cd891b0ac2244a12ac14300ae018410381f707ba17442e58f6f14c622bc1e68255063615546068858840f050c42f41f782860184912885e8287050c55881f7028601841ee8207052222b43cd88db115e154421848af87fe0f741fa8a63118a1702456c9170f37086c8f4420782860f3a0fbc14305320f3a0a1c06100ae00941fa879b06ea0de41b0837103ee489410383170285081e030922500ae0b1c10388ad1e1e3b8c0ed88f483ef))))) (q (q (q (ReplayFast.packedGroup 6 0x15e0b780570e0248440c142a792b622920a8c5d30b8e3c82062c56113dd015e1ce80cf00ae1dac062881502a214f2133c0cb07fe0a5c2d141ed87ba1a842aa82df07920b1c211416f8196109c0b74187803a00bc06d82a71d45038e31a83ff07fa0abc30e85bf0cce0d740c380e282df033c1fe81ed07fe1c3431a816f08fe190413c8643089e0d7c157835d04cd0d7e067864303da0f1431a83ff07fa00c400e8367109607bc17381b30b7e0d7c3334367854e00c400e81b106c2162457789e886c310f447642a7803a00bc47f416f819e07b4386847f019e0ff425e81ed0e1a05bc09d81878636032c018801d005e3ee406d861d0dce47cc22782a707920a6414b89bc82df033c0f6870d0636032c1ff816f07360f2414b85a30a7505be449886f02d205ba067c0cf030e050c0c1c3dd0c5a0c741c6414387ba1692067c3670286032c0678057084e060a067c3610c6a061c1ee83db0e0a1a0c05d826b05ce0b6c1fa83fd003a119c23f8279039607cc27280cf0c460e4c47a89010b1a19421b0c65b0c2e061c574860f06c21c14227847308ce11fc23e89d1131e05b4447447d839609e4317847d137e156c4e0447d87fa0fd427286510996132423e855b1359194632885ab12fa05b444046519e4e174c7c8462f8c5e27144b289d9133e22144d989e905521944308851101ca13247da4623938a25dc13e88e88c1f061c065853b813a012223ec71d13810d860c38ae900ae060c0c385090d49061e065842706c2050c29d805706c218dc0658187073a081c23e868713960e3229dc3610c6e1be43968997017600740178025005629ac13582db03e61a821b0c01d06c219fc396860f0e0e188c16d80bb04d611cc23f884b1f7214ec61183931762238a307c3610c1e1cb406582790f06265c16d86dc8f0709e430780cb05c61b763508681853207ca1b0c05706c21a0402b465b8562196c311468186ce060a29dc61f07ba00c400e85350a761a4c2ce90b68c4718d430b85be896f0ddc558442d9206255c21689368287185c37c814288cb0ff41fa86b909c90dc62328031003a12da103c2db05ca081a1b0c371140a0d844fe460f830e1c4c02b44cb8c1e274426588d88c1f183c46684c91191183e26684d3135118161ee83db0c0912de0d583d2859b0ff431282cc88fb187c4fd4207817609ac1e840cb896e015c83482070d02213442f860f0de2032c431883b08fa059c419460f896e015c103884d10be1b7c4364605855e188c300442d869a24120dcc6350859061e0dc8977130e1bbc4c14183830e060a2c6c58d120116be00e802f207d154e17182ef07910dc61b886dd0dae27221b8c37113890f2e1ee83db0d420e3431c82790c3e40421b0c6d70dde274213cc3dd03961542103c85f0d02154c1ce83610caa18dc10381d107ba0f6c13c86010c3e185c1c6427980c21a0416d80bb04d609e41e583771081154e1b080570d0221b442f86d706ce218a1b0c2070d021c1c5da885e840f1a0441e820706c2154c436885910be16bc383860e8b5f1a0402b86d712c6218a103c83d0396081c2d783170d021bf41e845af87fe0f741fa828d0c0913be2d784ef13f916be2d785b113d11dd610b82c28b1b163426688c08e5b0bcc17389968b1b131c264858d11c91c7626384c90b1a26ba387c9a50b0e267a373c3ff10d2167a180c60906010b1e1ba82c68847108c44b42c787fe168c16346a18aca23c44f4856d13d906160c2856511e1072e1ff801d005600941fa802f039629ac2de468190ce12dc06844b98ac2246a1a4c4b90691192e31a86370e1d18b631689f50c5a27a42ae89d88c5b248c2ad856113b9186e1ee85548c1f1584431455387ba154a302c31d0b8117de1a7922a8b770b8481c430186021c74839458d87b603d422e4127824e03444c541ed81a207b450445898ab6149c29688811336251c05c8e5e8ab30ffc1ee84310c32067457f418b8ab2247c0c589168ab3192c2c5858913c114f62f286c48997132c4dd44ef8b5a27c2261c5ab125112e61a78345126d12de2879068887b27642b189d488630f742614185830a15942b689e8884722dc2b688b28523125414843fb8802458a153c39d054d061e278818687f300f479643e587b623da1ccc23124110d4e1ec83fa86a30d441a943978dbe30721bec4930d010dce02183e2818b0c6c06243678c2e0df21b0c39d19bd034633480d08697021c48740df881a037a19ecfa722a10cb62e78988852317dc1fc418980be231a059c40101650546068812713160544148886682a3015c06889cd0b7627e41ff83f50b821f4c4f081230ad223f2091c3dd0639034602b81510ed605441b981ed00ae06241ce81230dc603444a58cfd0e59034609180570dc6034423d888481a3048c02b81ed02a2062423186e313660cb431b806104d602ec1b9839d06960f345d6833f0c0a18b41ee80e5067a1e043c38ffb0fa211b44cf842b0172200c21e84c70cd603440cc85e50a6a27621a5c12300ae0544371884f06e50cf653983e4865b015c371837303da05440c4839d109e0f42091c37300ae07b40a88189073a048c1e882df062e06161ee85650aaa27b2091c15110c6015c0a8833d084627d40f6818906e60ffc14b81850b46162c196812313550cf60a88373067a0a44431433d82a20dcc02b81ed0312) (q (ReplayFast.packedGroup 6 0xf6c2d080d50d06015c03080c507fe033c2d086f9019609e40e581511ede05be068828f02e10546062805700c21be413c80cf019600c400e8151035e0a3c0c189171226156c4884151818a015c03086f903960ffc06785a10cb647cc166842d122e171c79b40d580ae0074689879f23520b3448840cf818a185c32d863500ae0184227867f043a1674302842c804b009415780c50c6a18742df86490756015c03083dd07b611e4233871108ca049c80280c508e611e423380cf0c660f742a883fd097a015c06a8f651eba34547b5845308aa13d44e0895d0a96151465c40d5818a11cc23c8467019e18cc1ee855107fa12f423f805701aa151c2a1854919fe3d647ab84f512ba21ec4ca838b01ca319a06ac3fd097a031402b89ef13d227044cd89610b8e12ac1a28f630c863cc2067c3dd0aa20ff425e8057137226444d489af09563d5c2a38f64804b031402b80cb07fe00c400e83f5019e054401285a306fe03540c581b3051e3d6c6e38ee30b8232647b74151818a054430c844f0c8611cc23c847f028505460128209018a032c1ff83f50b3e03542398295051e170415480c507fa11e423384bd135226cc4dc89910956054206ac02501a1033e1d580c500ae018406583dd07b60354213847308fe19040128711200a050c1c280c500ae01843208643089e068423f8473041200bc00e80db006208dc0d88187055205bc06741a181960a54068418780ae3c248a48e6282df015c07f83911ced050e084802f003a036c1fe84bd02750426017801d01b60ff425e805703d9035622883ab018a015c03083ff07ba0f6c012802b0c86168c2cf855908621864117847308f211fc38890051762035402b888512961d4c4cf40d58756158c13e89ef06920b0a015c0250056035406285e5089e015c00e802f08e611fc06d82ff1b8e37246e08d71019e1c3c2a380b9128d035602b806107fe0fd4890402b818a18d402b80610c82310c2df4025818a18d402b806107ba00740158025005e09e4535855105ce1adc0db40c582120354062410981aa050c0d0821d021225f40b782af0562251c1a0896082df0684084835d1382050c02b80610d160ff41fa899713f618ec4a789f1135e132468841098286015c030872d0c3503560a1805700c203543968109024622341c641098196042414c86a08213015c03080d507fe1bf41fa85bd034227a40a186930aa6265c0f585cd1a2d03560a183ff04ce168c2cf80d5205e1a8206ac1f707fe050c02b80610b3e0a5c2d1839d0e0618dc13383fd07ba00740158025005e048c2a88a6b0d6e0bc417382df0b7e0d9c25e818702de035473c81090735061e16389f7030d0a5e18783ff0b460dbc37341f780ae018406584270e1907b61cd816f1cf1060e1ff83f50b7a015c0b882a6828707b41af81ed0342015c03080cb07fa0f7418e89e91226109c4e0818302863fac4f790e71336162c2558f6283db032c213805700c200740158025005e07dc0918a6b05ce07b414b83cb0e2907b60fb805700c20f742a8801d005e00940158a6b05ce298c09180cb084e060c1e581ed0e2907de31681f70d410dc62e990228553015c7ad81d1091e371a108c037106225d20d0c1a104220aa42b283d3033a12e448b41a18552032c0d08565052a40ba06ac01d005e037423a80d486cf0ffc31086250b3d061e1fe84bd030e0e4a1b0c0370805084610882a8859b015c12a42a98a8218b2153c2191e6d087602b80610d26339c67489968423082410881a180ae01841ff83dd07b60fd42b285a30b66187c34981a1043a46bc0e589970dfa40142168ce6843b015c03086930e5a032c3e08699132e0ac416d868108590846104854100ae018406583ff07ea050c1b8850f0e2a0c5c14c81f3037e170435482111eb6151c7b741b78c8216fa0c2c03706d105c6277892d09de130c49a412780ae018435b81ca819f0d9c4454057830a033c02b812701960ffc1fa812306ba1c54239846702e20a3c10e82a70b8212ac0db42a7a422033c4fc89e10ab627ba10ed2111332267c2ad899a836f08740678057024e06141ae871508e60ff487381d107fe48442cf80cb1f163de46ed852703163b640db829519d908760658185019e015c093835d0e2a0a3c091847308ce05c423f9211054e0b3425582a906ce05b410e42cd933e266c2d68924854f033c15389f88553033c02b8127030a0d7438a847307fa439c0e883ff2422167c7bb8dd9007a445a153c9ef0b5a24ca147c28f209905c61ee8057019e049c38883db0e2a190480292110d9a26fc4e28977139a27040b889a912ba182c2c386310a2210ac154864f068a43c210ed21100ae24ea0c2d211030a11e41c64185819e015c093864b24220f7438a87110c8203442aa855105ce1adc2df40d186c22bbc4f4856911e10316093850f0e29015e153818300ae108c065821d019e031406882a70e1a0e74166829706ea2a341e482df111a0612166c3ff07ba168c7f5421d80ae108c23a80cf07ba0074017843d0c4a0b3406a85af043a1b9c7f5421d87fe0f741b782c5043910f60c182a788e6015a062c057019e03142398a00818b033c4fc82a7019e27e409180c4884711b402b439b914a21bc05c889a87270dd409d4367910a161c43f435f86e2060a02bc05706bb109c06542a78ada23f20b7c2a71175) (ReplayFast.packedGroup 6 0x10b6298842c8c8f1124820424d808e093225dc6330975190e02586948c7f18cc663463d8a0a29ba31dc22114a118c61758af881830bc406044258c7a1092317c27314a518b62bd82608c4b110c85746238bce17d43514621974e157c5ab461d9416288c0b68a1e885f3cec7978cf91ce103c621780f108b9186e30d8e2d027e3aba30dc149028237f2307c49b165917de37485f68c171c9432381ac8c0b2a4454a86cf1525167600c89788acf159c512434f869e167437886df152d167654886db15290d1e1a3859c8acf159c5144603803231aa1a0cb1d162e0d0458745f78dde1bd45f945c38b862c7457682711609170e2e1827504e62b8a2e1cae104fa2c0a2dfc4dd243214fa2b6ca1b0ada30143788be88adb1bac37486e317cd0d165898b0b16220d14586444b875201820ccc437086a06621a6c44b01b10d1e1a68347238d0d3652c834d14cd0d3e53b8a790dae29f202bc0570ada15a4544431394b60c4c1a2834f14b10e961d483a50b850e5e42188b085a3301c7f78bff0db62f92069c2d101a615b459443518b7e2e5c1a88bd5068e2f7210acf3f042a306c1cb86e317e916fe1d58bd3172d16ce59d91b48b5f199419b45ad81fe39da2c8c59116d116765248a4b068229322c8cb790daa2dea2c6c5210fe50ede33987c9076e04f47128356830b013c0c2458b891624c22c4cfa719750cd644883351139161e10982171da512b667b87df0959159611087768ac308fc1ee455b846a169a279c4f3090a116a2acc5e30d11024e04984750d8e2cea2a9c52d0e31154624c81e48a9713dc3d3453387ee1f1c2e1430383ca125c18185310a6629022a4c4f90cd612ba2a2c55f07d5150e1dd84f902e514f61dd84f917c914ee141920d04fd144611985108a4b0eec14190f302e514461628bd889df02c405784a4899702bc09580dc899301bc057803284c309842e044c383ba3b3225cc50f24590b3e57a856d059d11f62eb8be4819305f4025806d03123f140d881ed018e03241c5426f807a09bc1f1447585d6223441444658afe259a22ac1c9151505460b7815088a7485c7f0444f8d3a28fa226c44d220510f62bd85bc83bf077c1dc8284887708cc8d043df8a5610dc1ef443189164112197c019065d0e162bf8384885b15f465040cb819629aa215c1cb05fa1e22211c2090fb9101e29083728807083c3ba43ff8752068a1fec49702e10fd624a84bc87bb15ec402402f83c200ba1edc6c10b850f2e2c0884487370ecc10689a687270d7c353438d890605c21c5ccf32271050e20e814286bf10741af4385893a05c21bfc67503690dbe20f901a86cf08cc783435f893a160c0b8435d8b4e1a2c85c43498aa6424a181c57b211d0bfe3ab911c85f71a440d38f52838f15f40e342cd84ce02a41db82c2858f124c20f81708553455425e42a78d2e3d4214cc3f10b210a5e0578ed703410a5620e91b1129d09e61dd8be484cf0ecc780421d84e62e3a0cac01f01c21d3c081401d803a06520d2c01d034907de00e90a2839300740e440f1803a03c20e0c01d038107b600e863e83cb007441541cd803a433a0e5c01d22fd071e00e90b280f7007403d41b7803a19620d7c01d22e5068600e8d2c831700746784187803a43820c1c01d1f7d05c600e8406818700740614033803a00ca0b7c7310ee221820a8c7f71131050e35d8b3a824f43f4545412389264562084c1c31119038e0718b41168e09cc5a640e381c62cfc13a8b4481c709c413e8b4881ab29ec0b58167153d034627884288007016420687410006434a067d0cd0d3a242a065c01d038e073401940c5803a0e9c0e44061803a409491886c680af307c543403182be2a2a017c1db1b3d00ae2709024804b0bec2fb401d803a180c062805700c2032c0128585089e00bc015870701aa09e40e5803113b2275406885d3052a1aa2018c0250a4a0072015c01d0c0603140128585089e11cc015402f803a180c06280250b0a113c02b80610e021be433e802b803a00ac4f08611134900ae00e860d0c162662012c0c500ae018401580250df2072a012c02b003a180c062863500ae0ffc012859f1a26049c2df4025818a015c03083ff07ea2cec37f80248057031431a805700c20ffc0158f6f1a2e265c2cf8479004900ae065802f018a015c03086f907ba15440b8802b051e0342017c02b003a031402b83ff07ba167c7ad84730aa2151c4f7860d133500ae0658427004b0314012801d0c06113c321812300ae018423986450dce050a012c0c500ae018438380ce803b031402b8061004a007437c8707019e260c4bd827903c90076062805700c20ffc1fe8031003a00bc09181510e161c040e5847308ce12f407180db02120e4c2d1837f0056062c0d98f5b1ede32647714151804a262c062863500ae01841fe83dd07b611cc23c864108ce12f44b789770e2225cc21584ab200a18cc21d8f571a12341c4ab87cb0b7e193c40081270a8a15444be412388fe0312012c0c507560094181830505f605440b7812308fe1564442887f0ab622020b7c0c508fe21c20a8c0c501aa11fc438819b10e500961d580c500ae018406580250df2033c13c81cb02a205bc68b4151804a0eac06a805700c2031431a80cb07ba0f6c4cb86831ca2031402b80610df209e41d580cf01a1035606780c500ae018431a83ff07ba))) (q (q (ReplayFast.packedGroup 6 0x25d21c9c503245a01e404f91d5218e135c29090971cb1024e042833505aa10642bd80790caa0e4c04f922d097211e40498fc3041225d43978919240a3a121c9c085066a0b543d091d5218e0e4c72e47a7a4223f0a3d0d20501091956042833505aa15ec20c91af00f21cfc28486b1013e24fc13581330176475432a909f212d15e61178578866b1a1c042c2d5066a021402181cd1ae6434c6b64085866a0b543d08d751aee13d40a48485010a46423d0c33505aa10642bd873f1aee05146b6433585aa15ec03c87a1039a140c91687a71b0e04fc16b8dcd035e027c4ed8db502660ca419a47a7883a1cbc44f47a185aa10642bd87a70f421ea639f8d87028a373a3d3c2d50f3f10642bd8919101d13f627e86ab212d0b5616a87a90f4e00dc3d880710e5e39dc20ec41d0f3e100448c47b18f521e9c73d920505a9164e2c98ffc8f4f0b543d387b30f5201e43d8803d009e019c393873b0a06106474391132336127c72947b38f4e0b543d48e91007a01e45ce87b183c2012473547a98d0e0b523d3d0ed05a91a1e02790e485ab0b546b88dc10d0e37143d38dc3007e0164206911100e23614397849f0f3d1e9e28184191b82124c911889e8d0f0b546b886871b810b5616a8dd10f0a42ac6d642d58086163c03c87a90f4e01e41f782d5009235ba16ac7851b52086c16a47a78b8a01e43d387a98092369a3d3c7851ade1a1c6d547a19b9a449c6e7479f8a0610648cd479582921e523c3c411029213d4242892b22851e1603c80488f0704ec1e78b1c87971cfc09783ca8d2b36946ca8dc707a607bc34a46559c9a051472e44758bea19541c743978f8e0ddc311838e82732cec23a8060812710642bd80930e1e2cec23a86ab00c245dc0ce806f02720e5a3bbc56f123108ae11585730652470a3bac13d01011dc62e88573043623523b7c573043619bc2e888d48ed700dc50181e1206246b206fc4190d76141c06f47538d66013c3a9475780de15e40fb475383c242b23a2c0370cea164c473474186e6111610484448e7f01bc24c8170810b021439740f781ee04b2396c1370e4b15ec7e183810b3d1c3e20c857b0d56024c119917686bf035454c835f15ad1b66226859e8d572cec23a917489fb10642bd8b7d0126167a226cb3b0d8e1524175888c819f12640378171089a033a26ccf2121563de2222c5211f850e4e2909096810b104439d87c3010a136411f86ab17010d7e0b68ada8667141c1c942978ba6175c6f3412d88320a5a07bc4190932442c07b812d06bd096615d87850d6906865198a2d04fa28ba096c4ff129d03de20c806f093204b405787a10ffa3b5c0d08163066623ac17a84450e1e0364485850d01ed056e09187a901ea09640ad435f89fe1064037835e81bf037c27e84010f7e1b64275471d982e27cc361435f86be1c3e24c806f088a274a385c3ef1e4d1c1e72d80748e0b07c42354703a0624642380d09d02511bfe05886428dd3105c37446fd8176310a37ac89f1ae1194608a8f7685130b3c52140838826093c144821b000a000404145798942128c8ed915c8aef016488a450b8aee15e2256c41309590ed628583b48a9310042a4433580de0cd2078c40b0ca100ee01e803a804f009c078443d883210f2060c2df01811bc625091ce8ddf148423540c98bde0322093c41f024d093621c824c8d8706dc34f465f90ca1b0c32f84bc8dd7199460a46bd8e262f4438a46b79b4a1adc6e341f98a1a07e2260c4ff098118162e586048a0b1ab4282449b80b2221a223c8cf1d71011e21c804684b3096431886bc876b111c1da43db89360f6a374c49f02e1082e1358d99104e05e4105876e8dcf1ecc25e46e38b362ea214bc499025a0a5a232c6911d52142c2d18677034e12f428c8464818b18dc06246df86523afa36ec48507e51a6602584c881073094041403b807600e472b414d829a3d62331ce7d0a5e3dc2121c2f1048516be43c8fdc895b1cec12788b903fd0cde19b86630b5d0dfe337837e814b08ac34c4047814a011c24584ad19ee39d40b48ff4824b127c09245798af2328a36dcf9f0fdd1b663a291288d6f089435b80728daf0884810807488470cc416143f188461cf21f6c3ed07e2206a367c6ad166d1b060118c268d6f092439b434d88020f6c7e342c985920d32354cfd904fd164e830859284931fec124414d9c523cbc756814d0e5e36fa1cec715073a1c3234ac5d30d291a9e1bc81208d43083c8f64699a3ba411234bcb9304e22ea234ac529237516d62da800d1fbd1a2624284f5217d1a1e02c83bc84cb217413245c9806e41da2dac22503b645b2297c50b203109262e485710492104c39f852f0abe16d2282c6cd0a091a0e123820f02de2672040c21701011a0634e823113b619dc154467f92aa250a335ca13101d199e02190768ccb3024361865f02e1196e1e782cd17c914166018cb310ca14142b646598ce641da317c55f17f9185e54886cf15290b4660382d10c2e1bcc3708c188c2f0b446038bf10db22fb2305c6170c15179651b85e515ca18ba2f2ca7704e2295224ac401092e12548ed859e8b5f16bc29f806f02e1141636486c305ba179419043db8a0a327a12fc42104be0f6a2dfccc30b7d15261fb8ed4891312242a44533880214ca328c5cd14c10bee28582fa81e300640784649862e1a02060c2e70181) (ReplayFast.packedGroup 6 0x21402c841700f2140c41c807900b2000c135824f03261a342818369009e3d7469890a700923bbc025822f03ea10b414d8f8706ba3de422482a7214a1e221aec037009e464427c8733218e485439590610c5d0a6e69890c70a420d72127c0bb1a2d064e0378e89000701642818369006e000c8698585081a013c20b806f00f2093c0248e7f1d66127c868813d0325093e1b48003072201642818369006e434c20b8ea506c23c42001c36900de01641ca824f1fc61cbc0018503082e0a6c759424f882e39fc3468d191a2e3dbc7b2844909260d5412787891ee60bf40b8439589ae0da602c84170a0637240218dd321a6363c1b0c49f24464642122c5090591051602b911681173a7c73192031e15016602c82451f523f8c02cc08b00b2373a045c36906c2010c02c8245011605146e6436980b201bc6b94145828a480c6c3436180b237020b1c07902c601243b38dac80b301641229123223e091216ac5090d010b2634e8646848b09140278395048a02147b584d71efd09160428de11b92010c208836900b2374a045c071095a1cba037c06f048a022c042803f21a63acc02c840d00e20da43978f6b082e140c14dc49f2335022e045824580de00fc038872f0e7602147ae89151b81022e01f8f3280df01e4045824500de0a5620b8092849f0a9c85d406f913e1cbc39d824500de021414a8f1b049e3c5a14ac06f0116091444f872f010a1edc02c83bd00b2415c38542458116227c39787b7010a091402c9149077a415c1f78de0848b01e40458245113e1ccc3958487010a374c2848493082e253c03780bb00920b54130cca51b69091644f87330e56121c6e7889f0e5e1cec04285b72006450a045c245113e1cbc3db808b113e1ccc3958cf9090e3732127c24f22850916042868719f2376a101d14707ee024a037c24500dd01fe33488fa80df461444f872f0e761cdc2768fab00de02147e98f8280df227c397873b1f5602148c291431efe34c413587330e961cdc38d803f041e0fb44088ebb00de1ba42b7820304020c8c004800d00fe04f405982a709b210e4883845a8457013c7e087430efe07842e686a0835715c42e383ac830b155c60a405780ae145c16741638aee405a012c0250e46208c32787eb04d6462433c414d890614dc33b413f844225d2098c06d08a903de245835281d3173481140cf8e661cac39b84ed017f15cc2c94085810a02fc2bd841901d2033c6808c4306c207440f081dd03d632d402589b6819f03a40678dc1017e106404280f70d1a130407a85131db903de06780e90535037e3078fc2819f03a405f8419010a01e4067868d039a140c20e922d0e5e027c06f80f501ee3f8c6e180031b0903de8f381630eaa25d46e540cf819e02fc07480f7083215ec48c81ba81ef370c6e284f50261033e07480bf0af610648d7808500f2033c35880930c3622242a085c105163f0c8bb84650d5503a605f84190af601e407482e70bfa02ec2aa826b04c103a60c280bf0af610648d7808500f203a434681cd0a0648b404f80f52322431c39b872f0a4214b4164871b1f4e273c09f8ed281d3061405f8419010a01e40d580f7013e053491684b908f611b40a483cf059a03a453b85d71f0105262bd870f1f86167c3928cae81ef02fc20c80e91b9e47547a78eea81d30f5c07b8149082203a46e641ab8af610648d7807905aa033c3d486550e763e9c7eb85b71b723adc09fc13f010106163cf80be8263016420683d90292121486b83f109c503de098880e817f02fc07b8d011886103458f80e881ef02fc05d826b01ed02fe0d580bf030a08ac5b08dc68457061420c8079013e1ac4115876b1b8108ae112841907b20e446e180750e5e10740988dc4830b3c246d2840d1fc60614397841d1e1906ae05f80f7a09203dc6e887531e3103de07b8059081a010c1b484d71bbd05366d392051e2d04c63e1873b0fda15bc3c340f7883a203a05fc0bf0f0a03dc09887370e5e1ccc276841d0e5637047ad8f57009e05343cd8f2f0ae61d120a6c037009e3d5c2818295010a1dbc7af83c5184218f43b9890708e6127c76e81d1035504c68a98fe31b8d03de05f8785010a01e4224878906fa03dc334815b02623d6c7978ead1ebe17441154131810a11241be879b083a1cbc03a40bf826210643c2829b081a0efc05f879b00ea1cdc397873309da1cec39587bb029201646dc8f611b8a1ddc3a240bf8536106404280790f2a3d846e28fe300061cbc75780bf123104c6042807902620124096861b09f605347ad44fb8f761cf4398879b00e904c60428079026214bc024850901ee45f4323861b0a9219a42a088891b823d6c7af80370ee10efe7b481851b8d0a6e7ac92051b8106ae11682c5009606ac0bd859d138e190c08290df224a0efc14d44c18a0648b403c809e87271064049433588920df2164c52d1d31058e224842a81eb15ec5cf8475083215ec8d791db212d02fe09580bf0802452c76b816311d60bd407a82c90c4a3f1a16ac5090d02024e2848838810b0b540498503245a07340428079013e0e4c19a8e791cee000c727439384d6140c0e684c70af616142d484a7035e276c09984c11162229c17e85d90fd213ea049c093010a0cd49028e7a866b1a1c049c2d5083202146e0857b12321cbc37a408585aa021404983350725195639787ab0e82)) (q (ReplayFast.packedGroup 6 0x1d6a05dd1f50e1e3f0a01ac2e70bfa00d420b85030852020c2aa81eb01760fc439d865503c200f476c91170ee618b41f240bb882e10a4041806d05ce0b6c0f981eb017607646218d091a0219c41c88d170396344a0ecc1eb008617140ec820718961c0c804420783d617142fc82e505b641ac394900b18aa072c5c186c5050e0f441688c6083b317e417282db1a52347c0e58b830d8a0a1c1df8d3281770ac4021919119f2431c86087330a421cac05d9009196e467c64840bb985a467c61c408384d6027405d873a806b076401a876b07e21cec32a91bf006e0784038819704dd00d617385fd0aaa07640418419006a12e43588549040e0794131403581060b9c16d81d904d607cc2fe855504e600d415782b19886426c68042af80860abc39990a8855f0b9c16d826b03e617f42aa87af06e6148439580430b8a1bbc37c824f1a52402462a424fa36a079201ac08303b20b9c2fe855505620acc0368419056a0e3c0b0843d0ade100411f808d011204a40198035055e093c6a242af80e2093c3978d29054a32a2139c5fd0bd60a1c2a481e5108d098e694820f212a3152127c5d3044a232c4058c42840f0b6c13582e507a217e417286c70bfe0ba422e8207049e35046998c61090a0f6420480370db5093e1dd90650baa26045f18c4b17e213442b984cf140507662fe82e70aaa07ac04180bb0e76096c04e85f905ca058425c86c68107020c0ec81eb01762a9439d42079a7241946a541d983b234bc62d900b0e521cc43598d1683b30b9c13582e504c617cc135808305ca17e436582e705b607cc103824f03b209cc5e685ab178d093e5bb8b750b562dea103c207189e19c469142078bfe0ba422e82e50bf21b2c20782e705b609ac0f985cd166a07840a88c4883b32ff460185b11791020e17285f90d96143c041876b07ca0fb435681d90e75020e28782e50bf21b2c10380831aa2143c68d85090cd63502041c509055e093c0f580bb01061ab404e8c431fc621ac41742af8a12143c27882e705ca0b6c17482af04d60eec1e880591a2e34f4242846f0da210e464d8c5b007a19fc66b8659195a03ec3d08cf48da334f468b83bb17c22f7c368866688df34f468b84f108de08543348666840f143c68682071a9602ec6a385cf077601aa3d8c0ff19ad076605d8207077607623cac4e50f2a13ea0a8c54702a11ea61d380608f1f107c1c246c3a2d61b2c30fc3a70131082e1058dda8bf712e431185550a9113f643c903687b72dbc3698b6c83b3173c5f84045808a076407f912d01090c7602a826e833b187c36141098386067418e81090bf63f0c11986230972143c32485bb1fce212c610878e833b15ec8bb819d0b3d061e2bd8a5709f9056e24983db02b60ed40c344bf897e0de425e47a1825603621e3c645078d1e7e08a849a8f2b089484a849a8f0f1f8c83d435d8b4e0d745d442c780da0b1a380c3230e01105686f838a8003000420a477980021de23c2c00119091dde0008c808ee700046414771800231da3b5c00118fd1d9e0008d668eb700046b44759800238fa3a9c0011c711d160008e2e8e87000470c47418002385239ec0011ab51cee0008c748e4700046fc4717800237d2385c0011be11c260008df28deb00046f546e7800238ea35bc0011bf91a860008dfa8d0f00046ab4685800237ba32ac00118f1193e0008d608c8f000471a463d800231ea317c0011ac518960008d5c8c1f000461545e98002380a2f3c0011c01177e0008d588bb300046ff45b7800237b22cec0011bed15de0008e448a6f000470d45318002390228bc0011c4114560008e1e8a2700047194505800238c227dc0011abd13960008e1089c7000471b44d98002385a26bc0011ac913060008e2c895b0004723449d8002384a24dc0011c51121e0008e3c88cb0004724445b8002355222ac0011c1911060008e0e883b000470244138002381a208c0011c9510360008d6a87f7000471543f5800238221f8c00118510fbe0008c8887db000464543e58002321a197c1fb21e6020205ac5e9065e0b2c05a43bf87a20b421dec09704b63e744518804875b055428a43958eb61d6438d87350e2e46521b4c6410699021601c8084825f2c9c09783cf059a2faa105c001041636a46b18aa50002082c6d48d63083602746e680c100da16a42818dd70a1e3774332818486c316a426384f70a09082e2e6820b1bb2083c1b0873709da3ec42938dc286c328ac6e1420b841e082c12382830efa1cc48e08dc28417082c10783b31b6e08cc1dd8ddd0d26169c29087191b8501e603c817086bb1a441e7429b85220f92130c96707ea259c8ed86e6849315fc34285a283eb07d4216422b8a121a4417d85a3034e125422041938bf6179c2988a0682c721e40d640bd8a8e373a042c0ff017901e61fd84e500df127432e817080b3173c469404f88d22f62001c5cd18d90006042800300de000424d8d728003000403c84330f4a013a000c04f0002000c02c91e707de098203cc04f0006104c2ba8ca509361c246e68db51b2e14045328d86809f370424d80028003000c000822b000201e4001804f0bbe3c3a000c00302c6064c00080431f82371c12487428327058c03c8003230a1ada0b1c079000636940b18da6810702ec68440798006021404180790092371a042c0031f523f8a027c0830007) (ReplayFast.packedGroup 6 0x29601f807f004e372427d81e5112a36942bd8c4518861a742cf8495051d01fe6e3821b000a371403f8d85007e05047cd80a51ae2043c6d2919d0e6a1d844a1852f1b95043e43b84fa81a3027435840a580fe36146e380051b8a123401f80271b9213ec20d80a5013a096c8c680991b82017407983d908120a7c36d822d0a7102966e180051b8a01fc6c281411f3635c427a86890e0e043c21980fb0142190c34a407f9b8e01fc10d8573007e00146e280271b9213ec20d8c451886027412d80c1013212446e083c31e6a0a846ca86b103a201040bc85291b8606341b5876280ff371c10d8573000a371403f8dc300ea1cbc1b58dc080ff36946e3821b007e00146e280271b9213ec20d8c45188607e424c873f1b96160c2c083bb09ee034201fc0271b9213ec20d8c45188636cc089809d1b4a08840528dc3035e371c100812d0e7e0ad46b8856f0b061604286803f12ce04742e9807e840313ec0898db3013a369411080750e5e3e9c0028dc5197636120d7c0a51b8613ec0898db3013a36940028dc5004e372462185511b0a1d7c27b8dcb1fb60c0c11a40a589f6044c6d9809d1b4a08840028dc5004e37246228c43090a13d400c8075014a19a439a8dc722ee1d840f291b513ae361425084a323b608d2089c4fb083610a42848db3004e372427d8dc30226371c44a8da5041a106c00281a51b0a0cf4194879923c612e46e541a583ca106c04b84a30af617ec25c86d8822737042b9800512723712068c50912ce211425e84bf07022e92002c4fb04d202746d28c43188a009c6e480051b6603446e181131b960eec12f8dc70baa01b40d78581034a08944b3849309fe1e2487f84bf07022ea2089c06d08b1034627d8269013a369412f8dc7044a009c6e4841b20ca01d46e587370e5e1aec283871b0f6e15cc06884eb09d2100422888050b7a370411f8541040200241f540d189f6009c6e4825f1b8e09a404e8da520ca372c0898d85044a01d439787b70d7604f4046810f1012058400384510a820fac6e04005867e097c6e380271b9213ec20d8219044636142df832901a2027415a8da504721aec8ce839521ba2bdc39b8005026e1c6c1978087228903461118d8504be371c10c84fb083641e46e1833d0fb60344218422384be371c10c8573067e009c6e484fb083605540898dcb056a02643f8825b0646088c6d242b59b96371c27d809d1b4a08e41a183cf0baa2ea212fc0271b9213ec20d806d039a0e1444a857b03ca072c6c28da504be120c6e182b51b66403c09b822100ea1cbc7d38da51b6608841d9832923d632345cc8af7014227dc1e4830f1ae246ac11a42b589f6009c6e4806d0396370c2bd81e508360ad427c8dcb0d761a4c2d942b5804e372427d806d0396370c44a8da5039a36142bd91cb0e6a3f2c37d82b18cd245dc2cf8233051f148441a8d9484d3009c6e485032459009e0138da5041e37040138da5220201d2125c2f100ba114a013c4fb013a009c1258268850f1fc41d187cc8497140c013c24b0a1e13ec04e841b018237142d480271b9637042d4818484972a9427d41a382b2176a09dd1c904124704125873308021ebc203859e8267440435941138836127c0aa899281af1b140ac861e8173143c5524027883601b4332401980ea3f341854017a1821714021909b1b3a005c27885030a1e14246ef8de71bb21214893867f0cb246646bc8d8d216a261200bc7a5086643042e282072136367420d8019004e35e40259191218e1cd429585230ec2005c6c680af13a61fe453280d71bb2377c4c280fb09ea47ba00bcd792322083c39a876118b2106c0368035017237640898ddf01f2005c01080a112be043c09e809b04ba105200bcdd90096035c06e80fb002e0b1451d83331bcd044e8c887350ec21cbc7d3804b00da010c7ef84f5028202845118adb15f630dc043801c8173464439787b71f4e1e946298043094e43fc6ef8409054a3f7c08980070ca612ec1f3402799f2227c6ec872f0f4a3e9c219915b21fe1cfc6384019840e426c2e290c11b3a106c13580352322431c3d287370e6a1484219879d0ec2006410789850766009c6bc813b0266126408e866904720d5c1ad82b70172180c3804027930a0ecc10791910e6e1dfc290806d04d6012c013817d206a3e9413983c910ae068a139c04b018e032c00e862082fb041c6264027809626141d98c5904d6074427e85bb10f2214413f82af1bce08fc0958645020e271c2408c21004d04ae03682f7151630440e081610d7602b200cd1910e6a1d8439b877f0f4a10cc8638521040e426c2e290c11b3a316420d806d04d600d41078273003205f46bc812b050e16ec43c82af01da0e041ba87110e2a1aec147864500610abe016817b052f271c17b4287858a012c2908c27239a147423f86ee82fb316467c8dd9079611646c68e1d1bbd006662c841b006a379c14b885103a205f46138019002a149427b84f91bbe37643c482c7149e1a6a0becc59005a008c0be852509ee13e46ef8e271bb109ce20d84b91bce0a5c1dd88510506074411f8fe1002a1b02103c5c5040e143c1318ff10ecd098e0ec826f04d6027c0ec840d0776175c3d38a2723f201aa0ecc04304c607620a8c40b02a109be0f09095088a0c72103c043040e098e20585470b9a23ca103c26b013e10a420c81d9a136)))) (q (q (q (ReplayFast.packedGroup 6 0x25c0178de901a700341e780a78466388c6d0402f812e32cc00683cf23f208cc0f780a7005e175c57640a78b9e1b3c0534059812e003443280d30eb6103402c84d681a7166c1048097001a01b420d81710906034c21484b7000a03846f481331ba9038624188650cd20b4423f87ff05c20b7406e820b0e7e12d40af835e81bb13e47e740d38cd2082427885091f9e082a02cc3bb00b20ddc1e74097825e025c00681e50af600141ea8fc30b3e19a406986910aa224fc25a84b7003e0b3407080dc81a70034097818f000a01b404b83d51f8608248e087351f9615ec2cf866901a612dc08286e90212040c18584f900e904266eb8ddd09ee175c13c41059f86007c39680dd077603862eb8b1c81bb08248e087370f3a43046d0823301c1034e002800d025e025c1ea8fc3041246cc21984190af6167c23a8669006a201c34980dd039a1aec1ee872d087a023411a81091f6e119c06940dda3821cd47e587370f3a46cc21981e5083215ec8d781eb19f20c2c6bb8db9218213bc1d98d9b06b6271c02582b701ba036c89d8105026107ae8e087370f3a1dfc39783d703ca120c6eb8dcd1b6e10241d983570e9207f429d418f884e025e09781e500da10642bd800d245a025c25c85030a1204e47e1859f0bf60e5c392823303de2082097c00d0c9e081c00241118a1a1a4409d4103a3221cd47e5830b0cce135c24180b380da106c0b840a79bc20cb46f1400d8e7a00140598d8123221ce400681e51b5e029c6d4848b06a6369a053c0a71ade001439e80b31b024644397841b00da00340b8856f03ca36bc0078dab03d627fa053c0050e7a02cc6c091910e5e106c036800d02e215bc0f28daf001e36ac2be857f0e6a3f2c399874b1f4e07ac61f824d1b5202060bc86910419003600280b31b02464439a8fcb0e661d2c3978fa7001a44741268dab092636a2006c483080200140598d8123221cd47e587330f5e1cbc7d387370f3a1c6c39c8d6f001a36ac2498da91b4e0d4c4098daf218e1e946c98521086645742cf872d1442082433482c3095e269c0b58080801b35bc00280b31b0246443978fa719760b0c00682451b51003600280b31b0246443978fa719760b0c0218fdf014e00340a0848308021cd47e587610e6e1da4509830b09ea36bc334811102e645dc2cf8305041208cc29081031b261d440c789b1096102ce00280b31b52464439a8fcb025e100424f8dab061619a4908859e825f1cf400280b31b52464439a87610e6e1e7420d81e51b5e19ac6d5812f1ade02bc8ef83ad0586100c28383b7015104be00280b319f236a2059c0b30e7a106c39f857d0afe12642a882230d2204ba111c1eb187e0836284905a81671cf420d8c3f0e7e055427f914504a2137415380b28403073423041fb866e054c1cf8098825f1cf46d780a900da106c6d5866509ee1ab4284812e816b010c03b81fb0e6e1cbc11f871b1f4e1dd404c402d8402140c552820d04be08040168503154a083401e81d104023f8c39787331f4e1cac033804d000e107c2d7809b06de04f48d18ebb16d63a82016c223041a08042818aa5083e097c0168f1b0e9a431c7328521075a0d9c2118ea0805b08341008503154a088c12f874d03c201b43c78035083e129c08790c70f4a03ec2908433037209a41d6868d01f205f41b38643026e00b405a8ae70c0205b428f8ae31f5e18c41e4426996d63a2212fcf5d049f3c242e6883f060d088e10682010a06088c7778aa516d63b22111c2010a062a941068219044618a4784422384260ab47118f5c843307740f08ec8841b08042818aa51b4e374c20f825f2322430467c90c70e6e365c6b985210e360eb46c38331041e3eec6da817713c5080632781c789361b9c31e874d0c52431c3d28685083a1484219804f035f2dac24e404f8d1a140c01a8417045e169c8ae85a121721014165868b009e01e20c6c5271faa33dc22d407f808600dc03f4179854e00d420b849302e20a6c0e3414583c2130a096c5731ffd044e294852d1ee1043e8c89031206503861cd81b480eb01d47c98f8120963db203acf6d1bc600f407080a91f0209bc03a40e19f0212b404e8895154a3e5423c814480eb3e543388f80804f0f6c37686e11715007e34380271b12044c01380750a1e140c00f8d8d01a34124002401f9b1636446c38d890d0e106c036801f1b02030444a85570dd6363a03ac0271b12043c5528686804f1a1c20d802701a23602013c02700ea3632013c0e1000a464439987af102635fc863852104d6113c201802682270274087c01f1b01038603a8d8d003e3624052c50d0d2204ec0024075844a01d439b84ed1fa6361200fc20f003d00fe12791411f85007e01f8d91003e001201fc005007e464439987af0e6e1dfc0218687241a174c2e68d8d1b1e0f8c40985211afe093c7e1843b0cd208246c180190766362c2b0827e807f464439987af0e6e1fec02186870b8a36346c383e3102614846bf820f01e2363c127843b0cd2360c00c83b30dae15846c5401fa3221cd43b08a3b0a8603841dd87370efe30bc61985d710a2077c14181d5003e1d3c67c8102804f36441dd91910e6e1dfc343806d186a30c42eb885103b60a0c0e88d7f047e1a0c6c781e5039614cc2e184b50929001601f807f014a370c0138dc909f622546d2857b000a371410782b10031) (ReplayFast.packedGroup 6 0x3fc087849c81e3020c07080a48107020c1c940dd81ba03b62db849b01c3452400140838106000a06ec00300f2037409180e122921e9486384870866149c215875281c31a1410386f50106012206ed06b0f721ca4228846908ce431c06e868500aa151482140dda18e03fc034920d0ad62b42068c575001f003c48e40bd87ee10042264061842a1c8403040a78a2641943a240a5893601e427185090dce044424380978b960d82041c8ef0106145c24d8f4f00d5020e02a88ef010614548538f4f0bcd020e20c86b1010615ec8d780970396056c87b80550832410c8ab91e503a20bb422080a70e45025e20c857b235e00dc0c380970e6601f439591e507e9025e8c88077044e17a203ec733032e1cac86391e50bd101e6023802f000601e432381150f721cc48c883fa80f300bc001807900fa027c04b87430ce21d4a04bc41709fe124c4a789b5035e19c4357817880fb01e40279079000600bc27f8493082e253c04182d500fa2e0c835813b02f21ee417e8115090d01f624d90550a2901e6017800321da423439787b70f3d016610d812c808f00bc001803700e21cbc3db8115008e43b424d4047800600bc023848507e6016424d406b893620b420e4059942606ea023c047000601640019013005d01660e384e2808f011c3a1804f80921d12023c02f041e4204001402f8a0a000c01785770b721b9a017c003005e11948768504805f000c017853707de141437380552292429c2ce84550f4a431c2198521009d00be28282070dcd007e1d0811f02bd000e06880028033055c03e40178cde174414c9014800b105c0ac86bf13bd000e00180051bca00646d685cd02a23742002c003003236b400280171ba1006600180d10ece006443b8dd88033000c0688dd1000603443b3809d0836030400c8ddf0d1e316462a81a305ee007c3dc87310f5a001403f881300ee0dcc8458d9d041214843cb8d78803f034400180191bbe1d9c04e801f1bca415c026800723b244bc09e8d8d0916468c3ae8352803f000c0688767013a001420d80c10d1e316462a81a305ee0ef412d918d1bce0264010801509f204f40aa8d8d05ae21246bc843321be271c87580db1f320dec11d4019800603443b3841b013a01b426380191bca096c8c680991ba20134204801f0f720fa42a081610972112a00fc00301a21d9c04e80191bca3744002840907b2463402e80210836096c04c84850182316462a87ad0f1a204c84591a50ade36746bc8433074a0a5a00cc00301a23744002807f07b212143b3809d0836030462c8c551e0607fc82e87b90f56261482b881306e6422c8d2804d1b3a14846bc843323c208b407682c51a9900462bf80b2801b19cc11080dc8007011c02c822f0006105c00f809f136a00ba001c06b008e016411780970416001400682330412472c001872f1bc2006438c8dd30cd214848de836a8007472c39b871b0efe1cbc7dd801103fe000c6dc401f80da1e3c0238059045e025c035820b001a08cc10491cb005e1cdc283879d00b6007c19d8137017a00146de91b306520e6c2558b1480b705543e684dd0249016603c85df00b2367c02d80790bbe106c04e80c1154a01640708d9e808f01e402385df083601646cf80a5154a027406080e18a06143c6cd921b1b4206146cb40a5808e01e42ef80591b3e016e006816f0fee03c46cb4047808e0034052805b012e02f6107806b0416472c123881d0059029602d806b008e025c3ad806d0f1e317462d80050f4a431c6bd84330a42012c34680f903ea18041658163055e06ca02dc06b008e025c105800d00b6378410791cb00321cbc33480051ba6431c1b5852107c1016e0028047001a01ac04b820b07ae016c0ff872f2395016e0068247041e472c40e8dce808f01ac023820b014a00141eb826b0dfa038433481030aea2e8c33480a5008e082c03c84d718a2373c05e806d08362a9404e80c1035206dc278850f08f611b414e85570966378c11f8d770b960e2c5fc8aeb159e0c5421b805b1d562f6a081cde11ba6010c27a8485061626343ed856f06d503862d38521218e0012052c047041600145c4860f218e1e9467c85210866013c22d40478af6106402c91af212e2e7c1f8862f000a14843ab8669003e122c023845b014a029e34680f4814b016400280431646135a035c07900d6029428686911ce6069c1f88a570bbd02960358079006a1424552860f0bbe1034340822f000a189410b87190a423f0c76d85a10b4e41fc14884050c161994595406b801a025c052806b01c2040c1dd826718c231946f480a70d3a064c284824904c1040e0068097014a01ac00280e1041e010c8e087330f5e0f8c290802f089e0d72070c0791b4226246cf40d381821a4c1188399078a0ec40d4857f03e20c7c83140798426154c0024059912a025a017c00d012e01ac02c802e80d7175c2e68de880b30eec13380a71bd100be017841700b210a404f806d012e01ac24982c700f216642cd845f055501ae017841700b210a404f8097001a082c0358de901a6029c58e8783075a04da035c53d09f247e459240598a0600be04b800d00b200bc07083bb0206378427b85d700d5040e1dd85cf17de25fc53b809f083619945f886d300d701ac5f240e180b2025c03a80e10a12082c002866b1bd1038604b8de9000a04ec335820a805f)) (q (ReplayFast.packedGroup 6 0x46400f838280db00340e88003092207c40358a6500da00dc88b8d211a0a324c2798d2480f300340278895083602740608557154a11e423d846d0a1200d4010814f00e6018402c823100221b0c001871f05461244035807906f20a4c06c806d00fb172c14440798b4e1564532860500db34c48a48c9c80c300340088021029e013c04e841b154a22540608003006a11e42ab806100f20bdc036831700fa0204377871906e60c3480f85868103003420d8895013a03042ab846b0b321d541678a3480fb00340108aa5013a106c060804f08f222542ab806100f2053c008806d006a0bdc18b80b30232079a008c00d09460042036c00d001e106c0398895154a143c332809d08f20d3c00680210836027455285090a1e11e40fd81b500fa268c43a806d016604642b3834080db003420d809d154a143c0da81fb00d901f60068aa50a1e06d4010814f083602740608035009e11e444a855700c201e4231846d0de207ec03e90bb0102189c7a2846a810318ac2cc835080fb0034552850f036a106c04e80c1009e008423c88950aae018403c81fb029e02cc08c81e71e8a0d1203cc2e30ab21c12030c00d154a106c23c850f0a1201cc0278895000601e417185e30bda0f34351806080f300341178aa5013a106c231846d0de200d4010814f009e03042bc81e901660a8c2bf8f3923b606b2036c3130b360d1a010c00d00e6013c20d809d012a008403681fb024204a42008499094601e2030c06100d501e60068895013a106c04a801500422a94001846d0a1e11ec23c87e701b60c5467e85a316fa167c03082090a421c647738f5f19323dca039cb89001901b60368877001901b6006841b013a013c04a805d00b201cc03a8003006e08c4026802100da168c33b85a70ade051c29081d100ce431c3938f6706d63d7a036c00d0836027404a8003006e08c4026802100da0a8c0e8921280e70034007841b112a0274027809500ba01643328021013201cc11886770b4e051c8fd828d042901ce006800f0836225404e804f012a017402c8665154a00840368479069d01b61b186a680d701d469b8d530dba350a02cc00d112a034c6dd83b10d260f1432581e8809f003404e841b04ae054c04c40498092044c77b40498a4e14a47734047942a284413e8a0c8083003400782c70afa107c1c2849309fe253c01a8080807300342109200805f003410b80b4801f01b4006c00f008e0034020804f0e86083c017800d0082013c3a185d70f0a1ddc0248043001e00e405b84f9077601dc81187370e6a1dfc3b0885103be0a0c2a1817503aa0652027c02f00921744293800f0cde010c2ca402f8092010c020800d005e10442c780a88093010400684e5001e00bc0534041801a00bc02487450a26174401785130e8a003c03f8058801b1064017857b001a010402790c70086003c290852d0b3e110433482fd09f201ca020c06b001a00bc0078039013e48b4236847b0006052402082632322431c0cb84d880e70e3483b4041893a121c27185650a2d0036020800d00d7140c04f922c801b00e4272802f0a26003c2608485013e48b4236847b0292003428a40418006126c02785e9008243ba027c57b083200bc01a8039212e2df407a868d0d5500be00784a7007200d4287802f009e1dc43a2849b00e61064916857b000600dc02a809f1fc61ccc39591e500ca17a407d822f212e2df407a875708861bfa027c00f008e013c03c806b0092027a035c57b0006027c8c890c70c5214847e190970516179c035807d100a0fd203cc50f245a01ce023800e809f000c017800f008e013c0078047007a01cc3a1909b0ea501ce2bd86930fea168a027c0490af60e62017c00321da000c007849b00aa161403f802f043614544ba8675019d00be01780030a1e003c023849b00aa161403f83c522a61cdc39787330ae6086c276872b06d602fc260866920b100be10d8102801f03740078073005e020c02780790125013e01c84490006013c8a38691014a10045be8c99022217a2049c08300e600bc02780030a12029408a87b90e62464428980970981020e039802f0072480c2248509052a020c3a182030cbe03b2041c073005e00e49018449010614bc10185d90ef62612041c07301061d140ec875281070a5404f80390892142432f920302ba0b241e782cd14ea29f451784cd0c36076427140738832020c3a280490125003e06e800f043600bc2c28039240611241c980490d6e126c001807f00aa01cc39b872f0e6615cc276872b054a02fc63e84c08207202c3ca400f81ba00e490184490436040c33487890ae21614001807f1ff2130400786b6820723842b8907481db057435084d90c0e02a206ec00307f600f4323810300aa429c10384130e823d3c721853080730374082800301da01e408480390e46141c35d811f0e2e15ec91683dd013e2cf414585a0823f00e42db854d031904260848039807203fc3a6849b00aa43dc032410989f21b34076841701ba140c2db81090e2e149c2e8866f13862fec0ce8c00821303b42db803d0a0601e406e81cd026a3f8c8638685164a1ccc2b4907081db03b40018109023e449c2dc8684823f042467c870882130374082c70b01c2191a081c75900920e443a040f1806e1e1a06ec00301da03c434280dd0b721c22078c0ed01e2012407680032292) (ReplayFast.packedGroup 6 0x31c0ae41a3813203b488c80d8804f009c2c8419f8a321692005c00b0691035e0058218801b035c006412b825600320cec00b08a60032059c0b30019006600c800c801f003c1394195834a0032002c0050019064e163800c8323002c127418f875a00320c6c00b04020032037c00f00dd062e197800c8117002c0454139801e04e20c4c00f0cc9061e005865a830b002c2ad417b87fe00320bcc00b08050326064800c82eb0c0c006417180160b32093c127001905be0058338803b003c00e416380163f72065c00f01950586545800c82bf1db4006415d801e0722073c00b01cd056e00781c082b3003c0f6415783ca00320aac00b058502a600580a882a7002c9124151a3c200320a7c00f03950526677800c828f003c22c41458312003209ad105001904ce1a5800c81f303e4006407b801e01ea098c00b23f104be007818a825b201c006412980163caa04dc09b00190226044800c80bf017c006412588420032091c00b1d4104860058cd2823f002c735411b80163c7a08cc00b1e1d044e0058f18821b002c792410980163372082c00b199d040e0058f2081ef002c73340f580163c9a079c00b1e1903be0058f0a81db002c73140c3801e030a075c00b1cd103760058e6c81b3002c78840d380163a7a068c25d0019023e047800c819f002c1e740c580160f42060c00b047102e60058234816b002c11e40a780163c52052c00b1e35027e0058f16813b002c732409980163c2204bc00b19a9025600581f2811b002c0f7408780163b1a041c00b1d9100ce007803281030264006407d929a003203cc087001901ce046800c80db107c006406b8836003202ec529043e2d6a02dc00b02890166006800b03620ae40bd845280af0034005824a809f070c324403f801e003422587a901310096006800b007d007e0058b5c802b08dc005c00d08360274358800d08360274060807300b2155c005806b006a000c01b801f0a1e01c439787330f6e1cac027825700f20b8402e80eb012a03bc00a90ed004a015c08a85710b8e3d641328f5680af3dac27a8f64804b000c8768037150229fc2e385631f7a3d7200ac00d027a095c001803700e21cd43b0872f0f6e1ce4039850f013a1b3420d80c1002a01642ab805700b60cfc1e286bd08e6187409a80b70c8607c415182d306f60e0404b806d0f0e13d4306817314d2009452e406d8ca23e2a02dc0150a7e04dc4c28a1d144613d436f401f801601cc02c801f00b6000c0409191218e065c0418f7680b73e440368f7c803f000c01b801f0ede027a02bcec11f223e2407b8f7c809f003404e841b00063f84027804d231d002e0068073154a016c2848479001e003404e889508362a942788665014a003404e889500fa0054001800b1d763de40a080570b15002e0018037002a015c00580d11d69002e00180371fc61cbc399872b00ce002c0ff40a5802a000c03a807d1efe3adc7ba848b0b96185c2e4407d8006015c3da406b801a01cc20d809d0182005400182f505de17b42f886350c6e057c04c823f04b62a9402d850900d612941a780b3051a15bc049807d1a4a35242e5825280fb01f4690866b1a6101f617782e305ea0054204807d195a140469f407d8c6a18e403e40938c6e18e46888d19182a3412036d013000501862128191033e2cca027c00d013a106c00a804e80b3003404e841b0182005412d918d0132017445a404fa44e0a8404c805d01e500c6018800c8073003c365865d07f900862b685f700421bb43728bec804317dc5f786f3182d005602d800d00b2005402780390041007e00f80028073000c281850900da007a010c09d00720184006841b013a000c358801f803e41247ab8f6103563d9200fc00321da3d9a00ac09308f2003420d809d0182013c04984a700b6005403685570d92029402c8021003e029c04f846b062e0d3a053c00d013a106c060855705c6129c01a83d31e6a07a41bf86a5012d029600684a700b6007c20d809d0042013c060810d006a0bdc2f1869f0c6a17bc31c8093002a01640368535013e1744337871d18261574607409f800601d424290ed1ebe32fc7b94097951e19345234015801a027420d81550fe2140c3e680990cc2096c00a921c81272a940064059803e013c02c80970072003404e841b0d620034027801f00b2025c01a841b013a00840608d3b01263e3400a807881270034001801f013a01647c586cd00c2024c7c440978006140c284850f1f123e340368f8b01271ef47bb405980b2016e05c800c802b0034007850f006a106c04e802102aa1fc489787cf0f9a016c04c811b06da00541e380c480f30bdc1e086452109016600f8059009e140c03680031fc61cbc3db8079010216e4041c66b1f0502067ad8f6f0f7a3dc2036c00d08360274060825b01320d942aa85f50b0222aa02cc00d003e013c04e841b00b2003404e800300723f8c39a8fcb0ec21cbc3db86c900da04f403c84f506162154542817303fe1b547cb406d9fc61cbc3db807900da3e5c3358f7080db13e442a8a8500da28c203ccf91022a3df2036c7b703fe135426991931f0501660aa805880c30034281828680b3026412d82868043003402e814f0129007e006800f083602740278021029e01cc03080590462225455280c1006a1424231846d0de201e403682e307860c444e7838703ee))) (q (q (ReplayFast.packedGroup 6 0x276840800e8133160c23a4097824a0e3a048c20f002d01b6811800e801b00340c4401380da004a045cb6b001d021e01a82fa810742540074081a066003a03fc02f1f7901ee2cb819e803301b400c406f8722003a032d00b001d016e02f81ce80b304942e0405780d610a2029c06d129d00be0f0800e804706c416280c0803b11cc23f8af0801b01bc006401389b6137c03d8080801f004c03f800f01d6005c2dc809c801f004c03f809d001e3f8c39785030f6e045491680dc8027021c009801d0026015400b807f00a6004c7f187330e56410c007806b01320572009c00f002e00d405d85210026044c29687a5010610cc025802f1442278c392802300ad00be053806b002e05540178123018e027c0ca866b0149004e8768016801f005c043800f002600748768112803b005c00e811b0a4e41f400b401d802e16e400b8fe30e661cac1fc80fd2086074486385210f4a10cc39a8fcb0f5e1cbc3db8055103e00d480b855f20ae022c02d810d02120fac094848902fa03e42288135101202a2009c00f00fe005c04e904b023d003e00b808700fe003c04e80f70f6a004c2dc80ea8027005c7f187330e560fe407e87351f961cbc3db90c700aa02442af905701160fac06e848908a202a440480731f6d003e00b803d00d6003c05e80c91fc6143c39b872f0e661c6c7d3872b0f4a431c29684330a42020c0258013120e01a402680fb0a2205540bc818b024602bc0c789c701b6027c02c801d09ea2d62009c0c9002e02f4007806b218e1484296808300963f8c3978fa70e6e1c6c287803d03a2157c2b4836702aa004c026818b024602bc0c780cb013e13d45fe40138192005c05e800f00d6431c29680830a4207441b381550ad2078c0eb809700961e9421a84330a4614ac7f187351f961ccc395872f1f4e143c0908091010e01fc01e83d700ca03ec07e80a1002647ac0bb81230992063c0448145013e0e2427a866b0ef22f22050c121002e024403580a10c86042c0c780ab013e1784336830a81931ed400b90c700aa005c8c8872f0f6e151400780bd0a42114428780170f4a10cc8c887330e560fe407d81b9006a120432090070412039431983090e5e1edc39b879d00aa02442dc90a703ae415c0458ceb0faa1f644d88793058203248af859f01ea1a3485d40c98cd21a4c0aa832706b102f6043807f002e029c02a805380a646443d290c70e5e1ccc0cb86110abe1edc39583eb22c20fe2029c0bd002d003e00b8087001e074402980a7017b123c18e82090a423f0c0644053801e07440548017012200f47f187370e661cd43ce872b0f5e3f2c82191f10912048404683df218e019c03487a50a42148c02980fb0202066421984350fca14443a3815502f20c943398358801f02f43da800e8193005c01e9117020502fe20090af2175003e7f187330e5602f400b803d0c521e94863806700d2020c2198521009a03ec1b391cd019e05c40bc800f15c502f60548087002e02f40538fe309f2035c9068737218e1f14290856b06ce05540b886730ded02f602a8017015201fc8c887a5218e1cbc39986110f6e1cac1fc80fd0132157c0cb845707d5026600b91910e661cac1fc87351f96024424480fd0117464439787b7218e1e9402a85230abe065c31f83ea810f022c03f809d002e480c09191910e661cd43d787610132044c0208245013e05540a0854b010e02a204ccfd5002d022e03f8017007a015404587290f72019403380fd002e02ec04c87a48177431c00b40998132102427340998c22015425384570a89022e3989191002d01fe8a4807f014e022c04f8017113e1ccc02087af1faa044a045c07f00d6005c8a480a701fe227c39787330a123e9c395911d02461cfc82487a5218e01a408984330ad2021c536811d02f2033c0b886e2810f044400b407f8e9a005e04c8003010e01fc08c83d9002e452404580710e5e02ec079840914bd02ee043811900fe005c03887330e561cdc27680ef01da112404c800300aa064c3c4856f043619a42c94087802e03bc0018099020a00d405d8691017a03640d18c9906aa125404340bd8176005c0778003013200d47ed81750412235c04340bb8176005c0778509017e03cc05480cf02e213dc58d81870b9603640ab857b092e02f425a859e817f005c02080ee8177005c07780bb01e601060a780408177005c07780030132015434e8105006a131c05f815701761254104821103ba021a05fc01701de29b412280ed01a6000c04c80d9022a0bfc3dc401782b61edc00b812d0005005e06c80d100063f8c39b84ed0e6a3f2c2c287330e5602648f2808702de005c05480371f7a07448a480ed00aa056c08280350ae602fc1b5866901e61aec064836919950346001815b0f6e034406c812d822a0262068c11901a202a427c80031fc61cd47e587370ed200dc0ab8483029a1964257820902aa19a4119915f0b1a021a068c0031fc61ccc395803702b61edc04c9149208604548f280ed03a2036404381570af6032407984f502c605341198154819304b4035880502861aec06880c9071d058e0ab80031fc61cd47e5815b1f4e041401a830b197619a4069915f002227aa0aed0fb0151056e3978fe3000505461d9820f0d5204fa063c06d031901660ad8094804f0784013405780d6015c03e819d02a2058c17982df00b2) (ReplayFast.packedGroup 6 0x143c1d59093000e00d40358161001a09b413b827b14aa00e45e48079012a05b40de8011960a030c55e400d802201ac01a83ab0a1e424c0b080030e2a19043888007001a0254046805f05e206f40258699006604ac12180b10d72180421681d1006e01dc108873300aa1ebc00a809d1f0500567ea805c801b004428783ab0e2a19043889093000e00d4006868d0d72049c300817f00b50036008850f07561c5432087112126001c01a800d0cfa119c05f80b300b24222006c3ab0006003c02485e5002201ac01a850f2126058400681330029003603580350756143c8498161000e02b4001800f0bca01e4024871505b2003400d8005075619f4321801c801b001c0068032802301ac01a83ab0a1e424c0b08003001e1c5405e851d00460044178888d0aae07848af8039003e0122011c3ab0a1e1c5432087112126001c01a868d0d721384300851b0165007e00380150096008a008c01f0756143c849803505ee01ac0b08003001e1c5405e85e500f214743208711000e00c434c81e10072012400a80110cfa45ac378854f0c0100e6136827b16c9007e1d5850f08ce1c52003c003005e001c01b80710e661cac00f4007800600bc00785c5000e00e43a68a191d0d001e001800f0766001c01ec005001e430401e809f2322431c07f87330a421cac03f842f0876396201cc0050b8a00e474640298a1e015a003c03f00c202a41d783b30772010c03d91910e661cac3a58003000e00fc03f8e8a800f10e407f8007010a09dc8964007807e02a48c887330e961cac02187a3087222f407f9149008a021401480070146184c03182bd03a61e0469a878a80f7001401f8e8f01c23dea030c03f1d0203847af4053a3821ccc39587370efe00bc2e6807c8093012434b827d043901265af8b5504ea2d5a01fc003001e00bc2eb820f07760a1487a877c80770254175816080570bac16e809480430324041401982f600ac04d401786360312009c20f001d002e005806b007d00360258014801701ac006801324590016001800f001600140648f3d0005002e2eb8005801600ec0c080050032008402480170ba6000c017803714060104037863b0e660ebc1dc872b0e96014c0308e7b1d5e342c68780ff1d3611c403186150fad018600b82251d5a387473b405383f23cba024c0190006002c04340218032000c00580870a5e005c2e98003005e01bc31d8f2e8033000c0058021005e3d6c82187290e6205bc4ba40058076002c0108049000a01847b840058326124c4b8807b22fa11241be850900a60064010800501560304069812e80930124030c00300160184043c06f1ebd0186249850900a6064c01a8003076a0d34037805d83223d72024c4930a12014c01a800300160084043403b8a1200d4001800b0042023403080490076124c19a805300ba021e7b88e7d1eb6051c88c8f6e80bb000c010800b011a0184024803b066a064c2b7801703c2280c399872b00ba021c4418e5680bb000c07f806880770084005808d00c2012412a803b00ba000c07f801703c2195c501405d801600847b88f6903f23874758404987a6005c05a898500ba3b4201dc00b0042198c001808d00420f4c005801703c2142401d80491dce2dcc01b8a03008205b47d1403b802e000c0fc852f0076393c72b85b51cf5021e00b802102a6021c29785d31cf9021e00b85d3130901860018021002e078419f879b016a0184043848f1eb5021e2e9801680c3005c00181e1011a2d7a00fc06700d201542d6400ba092002c001803d23221ccc395807f0006008401c8e868017412400f8003001e0084297898507664644107872f0016020c001800f004203a47c1400b9f4e00842978003001e083c4c292030a1200d4005814700c23ae465d8f7c80c3020c001401f800600847c2801f010501061128370807303648c8402795922b2c13e8ab2804300e434e80870d9a010405780390a121a7409d8041010e1b3403581890126009c010806106ea19dc2d182490afa029a013c50900721a7402080870d9a01ac0c48003011611cc26284bd055619dc8fd8131004d022e0458016810f00e434e8087002e02a4286813a811700e434e85090275021e001808b010e083c01c869d01423dcc0a780ae814300e434e8ce50c521484227915f1df1021e10780a1106a148404340a1800600bc088803903f202e47728233014102e60888003006e00d40a781751d2e3b8403b82110e5e001c7d390e88117022c00140398082037401c80b90a12036c23983210c320aaa06dc509000600e406780dd0042036a057c57b015e457a05cc50905c600d406e80b901be19da05cc2e3006a0aa40594039806a01ac06e850d01ca1c341ce803922ee05d405c40e581ba03942868035034e12543c840e5830a02e430c822881bf125405c40dd8d2205c406e85090006003c067804101be36e411085d700d9037e27b847c81bb0104001869101b701d40da800f23ae036c017848f1d1604fc901872f0b123af206dc97501b31ccc39580ff0101035e0df809481a7017c8c18ff30622025203ec281120e08fc026807c81a3037c0ab402d80ca00b2064c20f001e000a063cad3153605a457340bd83860c7c04a40bb95722adc13e8aae815f049409c40ab85660aba053c03504190296137800e814300d4115405d83b6017204fc10f001d)) (q (ReplayFast.packedGroup 6 0x8fc024813d00aa13d42e6808101f6019486087af234a10cc1b98521007a00347a083dd1b71003628880251ddd002e00280370012004c007802f2182002c00e820f2382339400887370e6614842e6877f0e5600e4015808100ce055c2bd915f047e03fc026806f07ba016401d80630096032a005c02f000a00dc0048013001e390c0528083063a08241108521234200ca002c0370012004c0078005004600bc809807f008a1ca43988765027e00c40068693003e457c02f88c2800b00dc7f187330e56005400b80090026143c005802f00ca00b4034857b0306050c35d83dd01f63ab40028b3900e6162c06a804f018d005e03f8f58802b3f8c39a8fcb0ec21ccc39587370efe00dc00784f501e20c2c02e807100aa1834080813d029600bc032806719fe340c0268e9500921f2c40c823f087e00ac2ee8221008d004e00980371fc61ccc395807f0085004e0098009007e3fc401780350d66055c2bd87370e661dfc395820f0056241c11f804d00322dfa009cb6b007d002e00480290036005c005800f1fe20084009874d19ca014c0138521006a00548af857b00da025a00dc0910052020c0214017811a003c0f080290036033c0308017018a0c64187833f148a0be45068a3900b6182440689b101fe0afa00cc06b0031001e003804080e3001c3d8406f80d60262002c0050e5901b6002862280c70014277406180d6057a02fc00501cd01760038cd6807f00fc054405b807e41ca02bc00706ad0156003817280a3001c1ad404980d6026a023c03f0cf101160028f64808700fc7af403b800a3a0a01cc0051ef100d601f8f86806700147a34031800a3cc2015c00704fd009e01f8e8a804700147ab4021807e00147bd401f800a3b7a00ec0051dd10026002800700d600bc007803700423d6c7bb86b321821d3439b87331dda3a1c04f877f0e5603ec033804d019209fc11f809b027a00242c5844713090026002802f001e25d40a8848f04221cdc3998f5b1a4e3ddc695800900a21c6c3d78ce5013e46941ef8523020210d4120850b040a0cac3f2401b800e023480e4011800e01b2006c23323e9001e003800d02e2006c0088003006e007403887330e5601fc00ac03f000600dc03887350ec21ccc395872f1f4e0b1402580351a6e3e1400a823300ea0344016401d800a00fc0018037002200347b38f8d1ef602947218f8e803700fc0018037001a01c4399872b003601fc7af401b807e000c01b80710e661cac0068d4f00fe3bc200ac005007e3dec27a87870866132c61b8ebc802300fc00680a90006280c03787330f5e3f547af400d8a1e001c00180b70756003c00681070c8a1c54008827500360054188801d02da2f2c0198bc2803b2afc0198aba8037001c001800f002209f413d850f075600343228715020e0ecc84980b7003a006c0b58023003e2a6c01c80ba803f0c44019801e80472ab40398a16803f2aa40398a0e80370074003810705ba02dc00d8acd062200cc561401d85ba001c05b816d02ce006c188801d00e62d440198b4a803b2a0c0198a5c8023001c00681070a1e004400e816d02ce007a00ecacb142a05ac0398aaa8023143c1d5800d0c8a1c5400381070006003c05b8015008a0c440b68ac500662b42006c005000e000c00783ab0a1e424c01a806b001a007406b80230e2602f40158095011a017c17881bd0d3200c42638027002209b423f803b02da2ecc42d8b2480772a8c00280c3026e0e0455c4011979205b4008402783020ebc1d983b9016e09ec13a802702da00ec023804301862ad2023c27503020ebc1d983b9016e066c02382bb1602030c55d4047807e1e0441285cd0d6900ee58480c31581009e01f8bcd17222f1c0cd85ab04b22f0a011c007003a035c0068003001e0ecc28780b70df2009c01d804704f609d40118bcb172200cc0cd8bc28047001c05b816d00462e5455a8033019a2e32023c007016e00ec1d9804502da008c023826d179e2af401980cd1789011e05b8bbd157200cc0668b9a8047045c011404597fe2f24019826d17ae066c5d9403b8076066c0218b0504da2bf2021c27b04ea2bca01dc03b04ea2c040198b0680772ccc5878033807e0c040c0808c804f0eac00e80d70a1e424c01a806b0075007600680070006003c1d5850f212600d400e8713002a0e9c00d816b02da009c0198073011e010c023403382d6009c00380350756068401980890087030c0e290de807305940114027875620840398add04fa2b4a011c023000500560038003001e0ecc28783ab0029008e1c08022803b00340038003001e0ecc28783ab003a005600a816b02da170c071811700460e0402482770071008e0028137029236e427a809f1e610076001800f0a1e0eac013802302da059c00e40278006003c28783ab008600740b3847f004d010e0398003001e11fc019c16d02d6010a006c003001e003406b83ab0a1e1c441d387152126001c01a83b90766006c0b5816d00460224039803300872aac13e8aa6806700fc05b90df08ee07140ac80c315b22b5456f84ab0cf5008e23f80468037006c00ec01d04fa007e5408073169d00765a180731479006e00380350756059c01390df00be07140618ae704fa2c92006c50f07561c44001800f001a0ea401580e302d6005600a827d04ea2d8a00acbc904e22dda006c003001e) (ReplayFast.packedGroup 2 0x6003c003800f041e003c002800b0d661ccc395802f120e0134040806521821ebc8d287350ec21cdc3ce877f0e5e0f5c008802b0b9a08fc024813d00aa13d425484ab0012014402b82c10f0200049034009801600140048013001e004435987350ec21ccc395802f120e013439b877f0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28024 : (runProg 6 (evenMask 217) (s28024,get4 s28024 0) p28024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h16 h21 h38 h52 h70 h80 h85 h100 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s28024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4724,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z5848 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z7084,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4104,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z4885 u8 8) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2272 108),Z6157,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3187,(R Z7256 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z582 16),Z4312,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),(R Z5102 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,(R (R Z6534 u98 98) u99 99),Z2464,Z2464⟩,⟨Z3297,Z7638,Z3297,Z3297⟩⟩,⟨⟨Z883,(R Z4539 u120 120),Z883,Z883⟩,⟨Z1546,Z5405,Z1546,Z1546⟩,⟨(R u101 Z2738 101),(R Z6767 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3563,(R Z7790 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1109 6),(R (R Z4759 u8 8) u14 14),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z2000 101),Z5882,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),(R Z7119 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z406,(R Z4148 u14 14),Z406,Z406⟩,⟨(R Z1252 u120 120),(R Z4915 u14 14),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z2320 101),Z6245,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3206,(R Z7334 u99 99),Z3206,Z3206⟩⟩,⟨⟨Z665,Z4368,Z665,Z665⟩,⟨(R u91 Z1430 91),(R Z5159 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R Z6580 u99 99),Z2541,Z2541⟩,⟨Z3337,Z7676,Z3337,Z3337⟩⟩,⟨⟨Z924,Z4610,Z924,Z924⟩,⟨(R u91 Z1591 91),Z5448,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6805 u68 68),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3992 u8 8),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 Z1149 21),(R Z4794 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2144 108),(R Z5986 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3090 108),Z7161,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z485 u14 14),Z4192,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1331,Z4978,Z1331,Z1331⟩,⟨(R Z2379 u102 102),Z6390,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3257,Z7389,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z728 16),Z4444,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1501,Z5197,Z1501,Z1501⟩,⟨Z2594,Z6670,Z2594,Z2594⟩,⟨Z3386,(R Z7703 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z970 91),Z4656,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,Z5507,Z1641,Z1641⟩,⟨(R Z2855 u120 120),(R (R (R Z6839 u68 68) u98 98) u99 99),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4038 u8 8),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1195 u85 85),(R (R Z4834 u8 8) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2252 108),(R Z6026 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3144 121),Z7227,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4270,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R Z5074 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,Z6486,Z2424,Z2424⟩,⟨Z3274,(R Z7526 u98 98),Z3274,Z3274⟩⟩,⟨⟨(R Z774 u80 80),Z4496,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1529,Z5324,Z1529,Z1529⟩,⟨(R u52 Z2652 52),(R (R Z6739 u68 68) u99 99),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3472,(R Z7754 u98 98),Z3472,Z3472⟩⟩,⟨⟨(R u52 Z1008 52),Z4688,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5724,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 Z2929 57),(R Z6876 u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R u37 Z1969 37),(R Z5853 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2950 57),Z7090,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z332,Z4114,Z332,Z332⟩,⟨Z1229,(R Z4891 u8 8),Z1229,Z1229⟩,⟨(R u37 Z2284 37),Z6164,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3194,(R Z7263 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4328,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1402 27),(R Z5114 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z6546 u98 98),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3306,(R (R Z7643 u98 98) u99 99),Z3306,Z3306⟩⟩,⟨⟨Z901,Z4546,Z901,Z901⟩,⟨Z1553,(R Z5414 u120 120),Z1553,Z1553⟩,⟨Z2766,(R Z6773 u68 68),Z2766,Z2766⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u6 Z1114 6),(R (R Z4765 u8 8) u14 14),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u120 120),(R Z5958 u68 68),(R (R u104 (R Z2061 u102 102) 104) u120 120),(R (R u104 (R Z2061 u102 102) 104) u120 120)⟩,⟨(R u121 Z2982 121),(R (R Z7128 u98 98) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4164 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4924,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2330,Z6282,Z2330,Z2330⟩,⟨Z3210,Z7350,Z3210,Z3210⟩⟩,⟨⟨Z670,Z4404,Z670,Z670⟩,⟨(R u21 Z1455 21),(R (R Z5179 u14 14) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2554 52),(R Z6590 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3352,Z7681,Z3352,Z3352⟩⟩,⟨⟨Z929,Z4624,Z929,Z929⟩,⟨(R u91 Z1598 91),(R Z5460 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,(R Z6823 u68 68),Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R Z4800 u8 8),Z1158,Z1158⟩,⟨(R u108 Z2156 108),(R (R Z5994 u68 68) u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3105,Z7170,Z3105,Z3105⟩⟩,⟨⟨Z495,Z4224,Z495,Z495⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨Z2388,Z6450,Z2388,Z2388⟩,⟨Z3262,(R Z7503 u99 99),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z733 16),(R Z4454 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1507,(R Z5231 u120 120),Z1507,Z1507⟩,⟨(R u52 Z2601 52),Z6684,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3410,Z7722,Z3410,Z3410⟩⟩,⟨⟨(R u91 Z979 91),Z4664,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1653 u80 80),(R Z5568 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2863,(R (R Z6846 u68 68) u98 98),Z2863,Z2863⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4046 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1200 u85 85),(R Z4842 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u100 Z2258 100) 108),Z6102,(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,⟨Z3158,Z7233,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z541 91),Z4288,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z5082 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2431,(R Z6496 u98 98),Z2431,Z2431⟩,⟨Z3278,(R Z7533 u99 99),Z3278,Z3278⟩⟩,⟨⟨(R u16 Z784 16),Z4504,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1534,Z5366,Z1534,Z1534⟩,⟨(R u52 Z2660 52),(R Z6746 u68 68),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3495,(R Z7760 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1026,(R Z4696 u120 120),Z1026,Z1026⟩,⟨(R Z1788 u36 36),Z5736,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2933 121),(R Z6883 u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1099 21),(R Z4740 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1973 37),(R Z5863 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2954 57),(R Z7108 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z346,(R Z4122 u14 14),Z346,Z346⟩,⟨Z1235,(R (R Z4898 u8 8) u120 120),Z1235,Z1235⟩,⟨(R u37 Z2296 37),(R Z6198 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3198,Z7284,Z3198,Z3198⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4348,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1422 91),(R Z5125 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),(R Z6552 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3314 u120 120),(R Z7650 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z911,Z4592,Z911,Z911⟩,⟨(R u27 Z1566 27),Z5424,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2777 u38 38),(R Z6778 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,Z7846,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1136,(R Z4777 u8 8),Z1136,Z1136⟩,⟨Z2112,(R Z5966 u68 68),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7135 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4174 u14 14) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4939,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6354,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3233,(R Z7359 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z716,Z4414,Z716,Z716⟩,⟨Z1470,(R Z5184 u14 14),Z1470,Z1470⟩,⟨Z2574,(R Z6596 u99 99),Z2574,Z2574⟩,⟨Z3373,(R Z7691 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z933,(R Z4634 u120 120),Z933,Z933⟩,⟨(R u16 Z1618 16),Z5488,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2824,(R Z6828 u68 68),Z2824,Z2824⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1173,(R Z4810 u8 8),Z1173,Z1173⟩,⟨Z2170,(R Z6012 u68 68),Z2170,Z2170⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z501,(R Z4238 u120 120),Z501,Z501⟩,⟨Z1356,(R Z5051 u120 120),Z1356,Z1356⟩,⟨Z2399,(R Z6458 u99 99),Z2399,Z2399⟩,⟨Z3266,(R Z7512 u98 98),Z3266,Z3266⟩⟩,⟨⟨Z763,Z4464,Z763,Z763⟩,⟨Z1515,Z5295,Z1515,Z1515⟩,⟨(R (R Z2641 u99 99) u116 116),Z6710,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3433,Z7730,Z3433,Z3433⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R Z1657 u80 80),Z5587,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2870 52),(R (R Z6853 u68 68) u99 99),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3713⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38),Z4060,(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38),(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨Z1206,(R Z4846 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2262 108),Z6121,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,(R Z7239 u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5086 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨Z3282,(R Z7538 u99 99),Z3282,Z3282⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4522,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1538,(R Z5393 u120 120),Z1538,Z1538⟩,⟨(R u37 Z2703 37),(R (R Z6754 u68 68) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3519,(R Z7767 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4708,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1885 37),(R Z5749 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2937 121),Z7047,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1104 21),(R (R Z4752 u8 8) u14 14),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5870 u120 120),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z350,(R Z4130 u14 14),Z350,Z350⟩,⟨Z1244,(R Z4904 u14 14),Z1244,Z1244⟩,⟨(R u101 Z2311 101),Z6224,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3202,(R Z7311 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z648,Z4358,Z648,Z648⟩,⟨(R u91 Z1426 91),(R Z5136 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),(R Z6564 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3322,(R Z7657 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z918,Z4600,Z918,Z918⟩,⟨(R u91 Z1584 91),Z5432,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2786,(R Z6800 u68 68),Z2786,Z2786⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4786 u8 8),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2135,(R Z5974 u68 68),Z2135,Z2135⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7142 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z475,(R Z4182 u14 14),Z475,Z475⟩,⟨Z1319,(R Z4962 u120 120),Z1319,Z1319⟩,⟨Z2371,Z6377,Z2371,Z2371⟩,⟨Z3240,(R Z7367 u99 99),Z3240,Z3240⟩⟩,⟨⟨(R Z722 u70 70),Z4426,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1496,(R Z5190 u14 14),Z1496,Z1496⟩,⟨(R (R Z2590 u98 98) u116 116),Z6654,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3380,(R Z7696 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1623 16),Z5496,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2850,(R Z6834 u68 68),Z2850,Z2850⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4032 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,(R Z4826 u8 8),Z1183,Z1183⟩,⟨(R u108 Z2197 108),(R Z6020 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3137 121),(R Z7206 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z508,Z4252,Z508,Z508⟩,⟨(R u27 Z1377 27),(R Z5064 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,Z6473,Z2406,Z2406⟩,⟨Z3270,Z7520,Z3270,Z3270⟩⟩,⟨⟨Z770,Z4480,Z770,Z770⟩,⟨(R Z1525 u14 14),Z5320,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2646 u99 99),(R Z6734 u68 68),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3446,(R (R Z7736 u98 98) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z1001,(R Z4680 u120 120),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5635,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2883 u40 40),(R Z6871 u68 68),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3724⟩⟩,⟨⟨⟨Z300,Z4094,Z300,Z300⟩,⟨Z1214,(R Z4856 u8 8),Z1214,Z1214⟩,⟨(R u108 (R u100 Z2266 100) 108),(R Z6134 u99 99),(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,⟨Z3180,(R Z7251 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨Z1394,(R Z5093 u14 14),Z1394,Z1394⟩,⟨(R u16 Z2451 16),Z6530,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3291,Z7566,Z3291,Z3291⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4530,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1542,Z5401,Z1542,Z1542⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6761 u68 68),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3539,(R Z7785 u99 99),Z3539,Z3539⟩⟩,⟨⟨(R u21 Z1053 21),(R Z4716 u120 120),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1896 101),(R Z5807 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2941 121),Z7052,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4726,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R Z5849 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R Z7085 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4106 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),(R Z4886 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,Z6158,Z2276,Z2276⟩,⟨Z3188,(R Z7259 u99 99),Z3188,Z3188⟩⟩,⟨⟨(R Z589 u44 44),Z4320,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),(R Z5104 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6535 u98 98) u99 99),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3300,Z7640,Z3300,Z3300⟩⟩,⟨⟨Z894,(R Z4540 u120 120),Z894,Z894⟩,⟨Z1547,(R Z5408 u120 120),Z1547,Z1547⟩,⟨(R u101 Z2740 101),(R Z6768 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3564,(R Z7794 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,(R (R Z4761 u8 8) u14 14),Z1110,Z1110⟩,⟨(R u104 (R u100 Z2042 100) 104),Z5910,(R u104 (R u100 Z2042 100) 104),(R u104 (R u100 Z2042 100) 104)⟩,⟨(R u121 Z2979 121),Z7123,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4154 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1253 u120 120),(R (R Z4917 u14 14) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z2322 101),Z6249,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3207,Z7338,Z3207,Z3207⟩⟩,⟨⟨Z666,Z4380,Z666,Z666⟩,⟨Z1447,(R Z5172 u14 14),Z1447,Z1447⟩,⟨(R u52 Z2544 52),(R Z6582 u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3339,Z7677,Z3339,Z3339⟩⟩,⟨⟨Z925,Z4614,Z925,Z925⟩,⟨(R u91 Z1592 91),Z5452,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6818 u68 68),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3994 u8 8),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1150 21),(R (R Z4795 u8 8) u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2147 108),(R (R Z5990 u68 68) u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u108 Z3094 108),Z7164,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z486,Z4210,Z486,Z486⟩,⟨Z1347,Z4984,Z1347,Z1347⟩,⟨(R Z2380 u102 102),Z6393,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,Z7396,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z729 16),Z4446,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1502,Z5201,Z1502,Z1502⟩,⟨(R u52 Z2595 52),Z6672,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3388,(R Z7704 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z971 91),(R Z4658 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z5514,Z1643,Z1643⟩,⟨(R Z2856 u120 120),(R (R Z6842 u68 68) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4040 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1196 u85 85),(R Z4836 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R Z6027 u68 68),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,⟨(R u121 Z3149 121),(R Z7228 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4272,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1382 91),(R Z5077 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6489,Z2427,Z2427⟩,⟨Z3275,(R Z7528 u98 98),Z3275,Z3275⟩⟩,⟨⟨(R Z775 u80 80),(R Z4498 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1530,Z5333,Z1530,Z1530⟩,⟨(R u52 Z2654 52),(R Z6742 u68 68),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3488,(R Z7756 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u52 Z1009 52),Z4690,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5728 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2930 121),(R Z6877 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1096 21),(R (R Z4733 u8 8) u14 14),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1970 37),Z5854,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2951 57),Z7092,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,⟨Z1230,(R (R Z4894 u8 8) u120 120),Z1230,Z1230⟩,⟨(R u37 Z2285 37),Z6166,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,(R Z7264 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z618,Z4342,Z618,Z618⟩,⟨(R u27 Z1403 27),(R Z5115 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2473 108),(R Z6549 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3309,(R Z7646 u98 98),Z3309,Z3309⟩⟩,⟨⟨Z904,Z4548,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2768,(R Z6774 u68 68),Z2768,Z2768⟩,⟨Z3572,Z7840,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u6 Z1115 6),(R (R Z4766 u8 8) u14 14),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u57 Z2067 57),(R Z5960 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2998,(R Z7131 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z429,(R Z4166 u14 14),Z429,Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4933 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,Z6286,Z2341,Z2341⟩,⟨Z3211,Z7352,Z3211,Z3211⟩⟩,⟨⟨Z703,(R Z4406 u120 120),Z703,Z703⟩,⟨(R u21 Z1456 21),(R Z5180 u14 14),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u52 Z2555 52),(R Z6591 u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3353,Z7685,Z3353,Z3353⟩⟩,⟨⟨Z930,Z4626,Z930,Z930⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨Z2811,(R Z6824 u68 68),Z2811,Z2811⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1160 21),(R Z4801 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2159 108),(R Z6006 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3106 57),Z7171,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z496,Z4226,Z496,Z496⟩,⟨Z1353,(R Z5038 u120 120),Z1353,Z1353⟩,⟨Z2389,Z6452,Z2389,Z2389⟩,⟨Z3263,Z7506,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z734 16),(R Z4456 u120 120),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1509,Z5240,Z1509,Z1509⟩,⟨(R u52 Z2604 52),Z6686,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3415,Z7724,Z3415,Z3415⟩⟩,⟨⟨(R u91 Z980 91),Z4666,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,Z5569,Z1654,Z1654⟩,⟨(R u52 Z2864 52),(R (R Z6847 u68 68) u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4047 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1201,(R Z4843 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2259 108),Z6105,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3161,Z7235,Z3161,Z3161⟩⟩,⟨⟨(R u91 Z544 91),Z4290,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z5083 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2432,Z6509,Z2432,Z2432⟩,⟨Z3279,(R Z7534 u99 99),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z787 16),Z4512,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1535,Z5367,Z1535,Z1535⟩,⟨(R u52 Z2662 52),(R Z6747 u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3508,(R Z7761 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R Z1036 u68 68),Z4698,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1789 u36 36),Z5737,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2934 121),Z7041,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R Z4745 u8 8),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u37 Z1974 37),(R Z5864 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2955 57),(R Z7109 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z347,(R Z4124 u14 14),Z347,Z347⟩,⟨Z1238,(R (R Z4899 u8 8) u120 120),Z1238,Z1238⟩,⟨(R u101 Z2304 101),(R Z6200 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3199,Z7286,Z3199,Z3199⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4352,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1423 91),(R Z5127 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2493 57),(R Z6558 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3315 u120 120),(R Z7651 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z913,Z4594,Z913,Z913⟩,⟨(R u27 Z1570 27),(R Z5427 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2778 u38 38),(R Z6794 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,Z7847,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R (R Z4780 u8 8) u120 120),Z1139,Z1139⟩,⟨Z2117,(R Z5967 u68 68),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7136 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4176 u14 14) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4945,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6357,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3234,(R Z7360 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4416,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1483,(R (R Z5187 u14 14) u120 120),Z1483,Z1483⟩,⟨Z2585,(R Z6598 u99 99),Z2585,Z2585⟩,⟨Z3375,(R Z7692 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z934,(R Z4636 u120 120),Z934,Z934⟩,⟨(R u16 Z1620 16),(R Z5490 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2827,(R (R Z6829 u68 68) u98 98),Z2827,Z2827⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4022 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R Z4815 u8 8),Z1180,Z1180⟩,⟨Z2181,(R Z6017 u68 68),Z2181,Z2181⟩,⟨(R u57 Z3123 57),Z7185,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z504,Z4242,Z504,Z504⟩,⟨Z1357,(R Z5057 u14 14),Z1357,Z1357⟩,⟨Z2401,(R Z6459 u99 99),Z2401,Z2401⟩,⟨Z3267,(R Z7513 u99 99),Z3267,Z3267⟩⟩,⟨⟨Z764,Z4468,Z764,Z764⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨(R Z2642 u116 116),Z6712,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3437,Z7731,Z3437,Z3437⟩⟩,⟨⟨Z995,Z4674,Z995,Z995⟩,⟨(R Z1658 u80 80),Z5596,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2872 52),(R (R Z6854 u68 68) u99 99),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4072,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1208,(R Z4847 u8 8),Z1208,Z1208⟩,⟨(R u108 (R u100 Z2263 100) 108),Z6125,(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,⟨Z3174,Z7245,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z555 91),(R Z4298 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),(R Z5088 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2438,Z6525,Z2438,Z2438⟩,⟨Z3283,Z7554,Z3283,Z3283⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4524,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1539,Z5397,Z1539,Z1539⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6755 u68 68) u99 99),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,(R Z7768 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z4710 u120 120),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5750,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2938 121),Z7048,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4753 u8 8) u14 14),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5871 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2975 121),Z7116,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z352,(R Z4140 u14 14),Z352,Z352⟩,⟨(R Z1249 u120 120),(R Z4905 u14 14),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2313 101),Z6226,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3203,Z7314,Z3203,Z3203⟩⟩,⟨⟨Z650,Z4360,Z650,Z650⟩,⟨(R u91 Z1427 91),(R Z5141 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),(R Z6566 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,(R Z7658 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z920,Z4604,Z920,Z920⟩,⟨(R u91 Z1585 91),(R Z5439 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2788,(R Z6801 u68 68),Z2788,Z2788⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4788 u8 8),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z2138 u44 44),(R Z5976 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7143 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4184 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1328,Z4966,Z1328,Z1328⟩,⟨Z2374,Z6381,Z2374,Z2374⟩,⟨Z3245,(R Z7368 u99 99),Z3245,Z3245⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4428,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R Z1498 u85 85),(R Z5191 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6664,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3382,(R Z7699 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1626 16),Z5497,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2852,(R Z6836 u68 68),Z2852,Z2852⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4034 u8 8) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,(R Z4827 u8 8),Z1184,Z1184⟩,⟨(R u108 Z2203 108),(R Z6022 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3138 121),Z7209,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z509,Z4256,Z509,Z509⟩,⟨(R u91 Z1378 91),(R Z5066 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,Z6482,Z2411,Z2411⟩,⟨Z3271,Z7521,Z3271,Z3271⟩⟩,⟨⟨(R Z771 u80 80),Z4486,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1526 u14 14),Z5321,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u52 Z2648 52),(R Z6736 u68 68),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3447,(R (R Z7738 u98 98) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u52 Z1002 52),Z4682,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5643 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2918 57),(R Z6872 u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3742⟩⟩,⟨⟨⟨Z317,Z4096,Z317,Z317⟩,⟨Z1216,(R Z4857 u8 8),Z1216,Z1216⟩,⟨(R u108 (R u100 Z2267 100) 108),(R Z6136 u99 99),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,⟨Z3181,(R Z7252 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4306,Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z5095 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6531,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3293,(R Z7633 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z859 65),Z4532,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5402,Z1543,Z1543⟩,⟨(R u101 Z2729 101),(R Z6762 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3545,(R Z7786 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u21 Z1055 21),(R Z4718 u120 120),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1897 101),(R Z5839 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2942 121),Z7056,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4728,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5850,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R Z7086 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4108 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),(R Z4888 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2278 37),Z6159,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,(R Z7260 u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u108 Z595 108),Z4324,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),(R (R Z5111 u14 14) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2467 108),(R (R Z6536 u98 98) u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3302,Z7641,Z3302,Z3302⟩⟩,⟨⟨Z896,Z4542,Z896,Z896⟩,⟨Z1548,Z5409,Z1548,Z1548⟩,⟨Z2753,(R (R Z6769 u68 68) u98 98),Z2753,Z2753⟩,⟨Z3566,(R Z7795 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1111 6),(R (R Z4762 u8 8) u14 14),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u104 (R u100 Z2044 100) 104),(R Z5918 u99 99),(R u104 (R u100 Z2044 100) 104),(R u104 (R u100 Z2044 100) 104)⟩,⟨(R u121 Z2980 121),Z7125,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4156 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1254,(R Z4918 u14 14),Z1254,Z1254⟩,⟨Z2325,(R Z6254 u98 98),Z2325,Z2325⟩,⟨Z3208,Z7341,Z3208,Z3208⟩⟩,⟨⟨Z668,Z4388,Z668,Z668⟩,⟨(R u21 Z1449 21),(R (R Z5174 u14 14) u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u52 Z2552 52),(R Z6584 u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3341,Z7679,Z3341,Z3341⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨(R u91 Z1596 91),Z5457,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2804 u102 102),(R (R Z6819 u68 68) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1151 21),(R Z4796 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2150,(R (R Z5992 u68 68) u98 98),Z2150,Z2150⟩,⟨(R u108 Z3097 108),Z7165,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z488,Z4212,Z488,Z488⟩,⟨Z1350,(R Z4987 u120 120),Z1350,Z1350⟩,⟨(R Z2381 u102 102),Z6400,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3259,Z7501,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z731 16),Z4448,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1504,(R Z5204 u120 120),Z1504,Z1504⟩,⟨(R u52 Z2597 52),Z6678,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3390,Z7720,Z3390,Z3390⟩⟩,⟨⟨(R u91 Z973 91),(R Z4660 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,(R Z5517 u120 120),Z1647,Z1647⟩,⟨(R Z2857 u120 120),(R (R Z6843 u68 68) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4042 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1197 u85 85),(R Z4837 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2255 108),(R Z6028 u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3150 121),(R Z7229 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4284,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R Z5079 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,Z6491,Z2429,Z2429⟩,⟨Z3276,(R Z7529 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z776,(R Z4500 u120 120),Z776,Z776⟩,⟨Z1532,(R Z5336 u120 120),Z1532,Z1532⟩,⟨(R u52 Z2656 52),(R Z6743 u68 68),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3489,(R Z7757 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z1010,Z4692,Z1010,Z1010⟩,⟨(R Z1737 u38 38),(R Z5734 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2931 121),(R Z6881 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1097 21),(R Z4735 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1971 37),(R Z5857 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2952 57),Z7093,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,⟨Z1232,(R Z4895 u8 8),Z1232,Z1232⟩,⟨(R u37 Z2291 37),Z6185,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3196,Z7280,Z3196,Z3196⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4344,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u27 Z1404 27),(R Z5116 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2475 104),(R Z6550 u98 98),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R Z3311 u120 120),(R Z7647 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z906,Z4550,Z906,Z906⟩,⟨(R u27 Z1558 27),Z5418,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2771,(R Z6776 u68 68),Z2771,Z2771⟩,⟨Z3574,Z7841,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R Z4768 u8 8),Z1132,Z1132⟩,⟨(R u57 Z2074 57),(R Z5962 u68 68),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7132 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4934,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6288,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3219,(R (R Z7353 u98 98) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z704,(R Z4408 u120 120),Z704,Z704⟩,⟨(R u21 Z1461 21),(R Z5181 u14 14),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u52 Z2557 52),(R Z6592 u99 99),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3359,Z7686,Z3359,Z3359⟩⟩,⟨⟨Z931,Z4628,Z931,Z931⟩,⟨(R u16 Z1609 16),Z5475,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2813,(R Z6826 u68 68),Z2813,Z2813⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R Z4008 u8 8),Z88,Z88⟩,⟨(R u21 Z1162 21),(R Z4802 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2162,(R Z6009 u68 68),Z2162,Z2162⟩,⟨(R u57 Z3110 57),Z7174,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z497,Z4228,Z497,Z497⟩,⟨Z1354,Z5039,Z1354,Z1354⟩,⟨Z2392,(R Z6454 u98 98),Z2392,Z2392⟩,⟨Z3264,Z7509,Z3264,Z3264⟩⟩,⟨⟨Z739,Z4458,Z739,Z739⟩,⟨Z1511,(R Z5264 u120 120),Z1511,Z1511⟩,⟨Z2613,Z6705,Z2613,Z2613⟩,⟨Z3417,Z7725,Z3417,Z3417⟩⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1655 u80 80),Z5571,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2866 52),(R (R Z6850 u68 68) u99 99),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4048 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1203,(R Z4844 u8 8),Z1203,Z1203⟩,⟨(R u108 (R u100 Z2260 100) 108),Z6113,(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,⟨Z3168,Z7236,Z3168,Z3168⟩⟩,⟨⟨(R u91 Z546 91),Z4292,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R (R Z5084 u14 14) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2433,Z6513,Z2433,Z2433⟩,⟨Z3280,(R Z7536 u99 99),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z796 16),Z4518,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1536,Z5371,Z1536,Z1536⟩,⟨(R u52 Z2665 52),(R Z6748 u68 68),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3510,(R Z7762 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R Z1037 u116 116),Z4700,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1879 37),(R Z5747 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2935 121),(R Z7043 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),(R (R Z4747 u8 8) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1983 u40 40),(R Z5865 u120 120),(R Z1983 u40 40),(R Z1983 u40 40)⟩,⟨(R u57 Z2956 57),Z7112,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z348,(R Z4126 u14 14),Z348,Z348⟩,⟨Z1239,(R (R Z4900 u8 8) u120 120),Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z6214,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3200,Z7291,Z3200,Z3200⟩⟩,⟨⟨(R Z644 u5 5),(R Z4354 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1424 91),(R Z5131 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2499 57),(R Z6561 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3316 u120 120),(R Z7654 u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨(R u27 Z1571 27),Z5428,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2779 u38 38),(R (R Z6796 u68 68) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3589,Z7848,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3978 u8 8) u14 14),Z35,Z35⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4784 u8 8),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2122,(R Z5968 u68 68),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7139 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z455,(R Z4178 u14 14),Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4952,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R Z6362 u98 98),Z2365,Z2365⟩,⟨Z3236,(R Z7364 u99 99),Z3236,Z3236⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4420,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1494 u85 85),(R (R Z5188 u14 14) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6599 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3376,(R Z7694 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z935,Z4638,Z935,Z935⟩,⟨Z1621,Z5491,Z1621,Z1621⟩,⟨Z2829,(R (R Z6830 u68 68) u99 99),Z2829,Z2829⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4023 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z4822 u8 8) u120 120),Z1181,Z1181⟩,⟨Z2188,(R Z6018 u68 68),Z2188,Z2188⟩,⟨(R u121 Z3132 121),Z7187,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z506,Z4246,Z506,Z506⟩,⟨(R u27 Z1367 27),(R Z5060 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2402,(R Z6460 u99 99),Z2402,Z2402⟩,⟨Z3268,Z7517,Z3268,Z3268⟩⟩,⟨⟨Z765,Z4470,Z765,Z765⟩,⟨(R Z1521 u14 14),Z5313,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6731 u68 68),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3441,Z7732,Z3441,Z3441⟩⟩,⟨⟨(R u52 Z996 52),Z4676,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨Z2874,(R (R Z6855 u68 68) u99 99),Z2874,Z2874⟩,Z3718⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38),Z4078,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨Z1210,(R Z4852 u8 8),Z1210,Z1210⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z6130 u98 98),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,⟨Z3178,Z7247,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z557 91),(R Z4300 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),(R Z5089 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u16 Z2439 16),Z6526,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3284,Z7556,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4526,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1540,Z5398,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6758 u68 68),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3536,(R Z7782 u99 99),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z4712 u120 120),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1894 101),Z5751,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2939 121),Z7050,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1107 6),(R (R Z4756 u8 8) u14 14),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1998 101),Z5872,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2976 121),Z7117,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4142 u14 14),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1250 u120 120),(R Z4910 u14 14),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2316 101),Z6228,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3204,Z7319,Z3204,Z3204⟩⟩,⟨⟨Z656,Z4362,Z656,Z656⟩,⟨(R u91 Z1428 91),(R (R Z5144 u14 14) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R Z6568 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3331,(R Z7659 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z922,(R Z4606 u120 120),Z922,Z922⟩,⟨(R u91 Z1586 91),Z5441,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,(R Z6803 u68 68),Z2797,Z2797⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1147 u70 70),(R Z4792 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2140 u44 44),(R Z5982 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3052,(R Z7144 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R Z481 u14 14),(R Z4186 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1329,(R Z4975 u120 120),Z1329,Z1329⟩,⟨(R Z2376 u102 102),Z6382,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3246,(R Z7369 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨(R Z1499 u85 85),(R Z5192 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2592 u98 98),Z6666,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3384,(R Z7700 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z964 91),Z4650,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1628,(R Z5503 u120 120),Z1628,Z1628⟩,⟨(R Z2853 u120 120),(R Z6837 u68 68),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4035 u8 8) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R Z4831 u8 8),Z1193,Z1193⟩,⟨(R Z2222 u99 99),(R Z6024 u68 68),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z3142 121),Z7210,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z510,Z4260,Z510,Z510⟩,⟨(R u91 Z1379 91),(R (R Z5069 u14 14) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,Z6484,Z2415,Z2415⟩,⟨Z3272,(R (R Z7522 u98 98) u99 99),Z3272,Z3272⟩⟩,⟨⟨(R Z772 u80 80),Z4488,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1527,Z5322,Z1527,Z1527⟩,⟨(R u52 Z2649 52),(R Z6737 u68 68),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3449,(R (R Z7739 u98 98) u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u52 Z1005 52),Z4684,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2924 57),(R Z6873 u68 68),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3743⟩⟩,⟨⟨⟨Z320,Z4098,Z320,Z320⟩,⟨Z1219,(R Z4858 u8 8),Z1219,Z1219⟩,⟨(R u108 Z2268 108),Z6145,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3183,(R Z7254 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z570 16),Z4308,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1396 27),(R (R Z5098 u14 14) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2462 108),Z6532,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3294,(R Z7634 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z866 65),Z4536,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5403,Z1544,Z1544⟩,⟨(R u101 Z2732 101),(R Z6763 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3546,(R Z7788 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4720 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1898 101),(R Z5843 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),(R Z7058 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4730,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5851,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 Z2949 57),Z7089,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,⟨Z1228,(R (R Z4890 u8 8) u120 120),Z1228,Z1228⟩,⟨(R u37 Z2281 37),Z6162,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3193,(R Z7262 u99 99),Z3193,Z3193⟩⟩,⟨⟨(R u108 Z607 108),Z4326,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),(R Z5112 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),(R Z6545 u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3303,Z7642,Z3303,Z3303⟩⟩,⟨⟨Z898,Z4544,Z898,Z898⟩,⟨Z1552,(R Z5412 u120 120),Z1552,Z1552⟩,⟨Z2764,(R (R Z6770 u68 68) u99 99),Z2764,Z2764⟩,⟨Z3569,(R Z7796 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u6 Z1112 6),(R (R (R Z4764 u8 8) u14 14) u120 120),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u104 (R u100 Z2055 100) 104),Z5946,(R u104 (R u100 Z2055 100) 104),(R u104 (R u100 Z2055 100) 104)⟩,⟨(R u121 Z2981 121),Z7127,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4162 u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4921,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨Z3209,Z7342,Z3209,Z3209⟩⟩,⟨⟨Z669,Z4398,Z669,Z669⟩,⟨Z1451,(R Z5177 u14 14),Z1451,Z1451⟩,⟨(R u52 Z2553 52),(R Z6589 u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3351,Z7680,Z3351,Z3351⟩⟩,⟨⟨Z927,Z4622,Z927,Z927⟩,⟨(R u91 Z1597 91),Z5459,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6820 u68 68) u99 99),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1152 21),(R Z4797 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2155 108),(R (R Z5993 u68 68) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3100 u116 116),Z7166,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨Z1351,Z4988,Z1351,Z1351⟩,⟨Z2382,Z6449,Z2382,Z2382⟩,⟨Z3260,(R Z7502 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z732 16),Z4452,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R u52 Z2600 52),Z6682,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3403,Z7721,Z3403,Z3403⟩⟩,⟨⟨(R u91 Z977 91),Z4662,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5567,Z1650,Z1650⟩,⟨(R u52 Z2860 52),(R (R Z6845 u68 68) u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4044 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1198 u85 85),(R Z4838 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 (R u100 Z2257 100) 108),Z6101,(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,⟨Z3155,Z7232,Z3155,Z3155⟩⟩,⟨⟨(R u27 Z531 27),Z4286,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R Z5081 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,(R Z6494 u98 98),Z2430,Z2430⟩,⟨Z3277,(R Z7530 u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z783 16),Z4502,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1533,Z5345,Z1533,Z1533⟩,⟨(R u52 Z2658 52),(R Z6745 u68 68),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3491,(R Z7758 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z1016,(R Z4694 u120 120),Z1016,Z1016⟩,⟨(R Z1787 u36 36),Z5735,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2932 121),(R Z6882 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z4738 u8 8),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u37 Z1972 37),(R Z5858 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2953 57),Z7094,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z343,Z4120,Z343,Z343⟩,⟨Z1233,(R Z4896 u8 8),Z1233,Z1233⟩,⟨(R u37 Z2294 37),Z6186,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3197,Z7282,Z3197,Z3197⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4346,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1421 91),(R (R Z5123 u14 14) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6551 u98 98),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨(R Z3312 u120 120),(R Z7649 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z908,Z4552,Z908,Z908⟩,⟨(R u27 Z1560 27),Z5420,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2776 u38 38),(R Z6777 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3575,Z7842,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z4773 u8 8),Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R Z5965 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7134 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4172 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4937,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6353,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3232,(R Z7357 u98 98),Z3232,Z3232⟩⟩,⟨⟨Z707,Z4412,Z707,Z707⟩,⟨(R u21 Z1467 21),(R (R Z5183 u14 14) u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2560,(R Z6594 u99 99),Z2560,Z2560⟩,⟨Z3372,(R (R Z7688 u98 98) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z932,Z4632,Z932,Z932⟩,⟨(R u16 Z1614 16),Z5482,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2815,(R Z6827 u68 68),Z2815,Z2815⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4016 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),(R (R Z4809 u8 8) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2168 u98 98),(R Z6010 u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z3112 57),(R Z7178 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z499,Z4230,Z499,Z499⟩,⟨Z1355,(R Z5047 u120 120),Z1355,Z1355⟩,⟨Z2394,(R Z6456 u98 98),Z2394,Z2394⟩,⟨Z3265,Z7511,Z3265,Z3265⟩⟩,⟨⟨Z761,Z4462,Z761,Z761⟩,⟨Z1513,(R Z5294 u120 120),Z1513,Z1513⟩,⟨Z2633,Z6707,Z2633,Z2633⟩,⟨Z3432,Z7726,Z3432,Z3432⟩⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨(R Z1656 u80 80),(R Z5581 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2868,(R (R Z6851 u68 68) u99 99),Z2868,Z2868⟩,Z3710⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4052 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1205,(R (R Z4845 u8 8) u120 120),Z1205,Z1205⟩,⟨(R u108 Z2261 108),Z6114,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3172,Z7237,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z550 91),Z4294,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z5085 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2434,Z6523,Z2434,Z2434⟩,⟨Z3281,(R Z7537 u99 99),Z3281,Z3281⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4520,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1537,Z5372,Z1537,Z1537⟩,⟨Z2700,(R Z6752 u68 68),Z2700,Z2700⟩,⟨Z3517,(R Z7766 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z4704,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u37 Z1880 37),(R Z5748 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2936 121),(R Z7044 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z4748 u8 8),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5869 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2973 121),Z7113,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z349,(R Z4128 u14 14),Z349,Z349⟩,⟨Z1241,(R Z4902 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2310 101),Z6222,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,(R Z7310 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z647,(R Z4356 u120 120),Z647,Z647⟩,⟨(R u91 Z1425 91),(R (R Z5134 u14 14) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),(R Z6562 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,(R Z7655 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z916,Z4598,Z916,Z916⟩,⟨(R u91 Z1580 91),Z5431,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2784,(R (R Z6797 u68 68) u99 99),Z2784,Z2784⟩,⟨Z3591,Z7852,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3980 u8 8) u14 14),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4785 u8 8),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2134,(R Z5973 u68 68),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7140 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z459,(R Z4180 u14 14),Z459,Z459⟩,⟨Z1307,Z4955,Z1307,Z1307⟩,⟨Z2368,(R Z6366 u99 99),Z2368,Z2368⟩,⟨Z3239,(R Z7365 u99 99),Z3239,Z3239⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4424,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1495 u85 85),(R (R Z5189 u14 14) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2589 u116 116),(R Z6600 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3378,(R Z7695 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z936,Z4642,Z936,Z936⟩,⟨(R u16 Z1622 16),Z5493,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2847,(R Z6833 u68 68),Z2847,Z2847⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4026 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,(R Z4823 u8 8),Z1182,Z1182⟩,⟨(R Z2193 u44 44),(R Z6019 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3136 121),(R Z7205 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z507,Z4250,Z507,Z507⟩,⟨(R u27 Z1368 27),(R Z5062 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2404,Z6469,Z2404,Z2404⟩,⟨Z3269,Z7519,Z3269,Z3269⟩⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R Z1524 u14 14),Z5316,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6732 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3443,(R (R Z7735 u98 98) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u52 Z999 52),(R Z4678 u120 120),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5634 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2877 52),(R Z6869 u68 68),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3722⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38),Z4090,(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38)⟩,⟨Z1212,(R (R Z4855 u8 8) u120 120),Z1212,Z1212⟩,⟨(R u108 Z2265 108),(R Z6132 u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3179,(R (R Z7248 u98 98) u99 99),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z558 91),Z4302,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R Z5090 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u16 Z2445 16),Z6529,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3290,Z7565,Z3290,Z3290⟩⟩,⟨⟨Z830,Z4528,Z830,Z830⟩,⟨Z1541,(R Z5399 u120 120),Z1541,Z1541⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6759 u68 68),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3538,(R Z7784 u99 99),Z3538,Z3538⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4714 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1895 101),Z5752,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2940 121),Z7051,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z4757 u8 8) u14 14),Z1108,Z1108⟩,⟨(R u101 Z1999 101),(R Z5874 u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),(R Z7118 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u80 80),(R Z4146 u14 14),(R (R (R Z400 u68 68) u70 70) u80 80),(R (R (R Z400 u68 68) u70 70) u80 80)⟩,⟨(R Z1251 u120 120),(R Z4914 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z2317 101),Z6237,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3205,(R Z7333 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R u91 Z1429 91),(R Z5146 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R Z6578 u99 99),Z2537,Z2537⟩,⟨Z3333,Z7675,Z3333,Z3333⟩⟩,⟨⟨Z923,(R Z4608 u120 120),Z923,Z923⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6804 u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3990 u8 8),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1148,(R Z4793 u8 8),Z1148,Z1148⟩,⟨(R Z2141 u44 44),(R Z5984 u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3075 u44 44),Z7160,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4188 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1330,Z4976,Z1330,Z1330⟩,⟨(R Z2377 u102 102),Z6389,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3247,Z7385,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z726 16),Z4442,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1500,Z5194,Z1500,Z1500⟩,⟨(R (R Z2593 u98 98) u116 116),Z6668,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3385,(R Z7702 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z967 91),Z4652,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,(R Z5505 u120 120),Z1634,Z1634⟩,⟨(R Z2854 u120 120),(R Z6838 u68 68),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,(R Z4833 u8 8),Z1194,Z1194⟩,⟨(R u108 (R u100 Z2251 100) 108),(R Z6025 u68 68),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,⟨(R u121 Z3143 121),Z7212,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z511,Z4268,Z511,Z511⟩,⟨(R u91 Z1380 91),(R Z5071 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,Z6485,Z2418,Z2418⟩,⟨Z3273,(R Z7525 u98 98),Z3273,Z3273⟩⟩,⟨⟨(R Z773 u80 80),Z4490,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1528,(R Z5323 u120 120),Z1528,Z1528⟩,⟨(R u52 Z2651 52),(R (R Z6738 u68 68) u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3470,(R (R Z7740 u98 98) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u52 Z1007 52),Z4686,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5721 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 Z2925 57),(R Z6875 u68 68),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4100,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),(R Z4884 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u100 Z2269 100) 108),Z6150,(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,⟨Z3186,(R Z7255 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z576 16),Z4310,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1397 27),(R Z5100 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u104 Z2463 104),(R (R Z6533 u98 98) u99 99),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3296,Z7637,Z3296,Z3296⟩⟩,⟨⟨(R u65 Z872 65),(R Z4538 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1545,(R Z5404 u120 120),Z1545,Z1545⟩,⟨(R u101 Z2734 101),(R Z6765 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,(R Z7789 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4722,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R Z5847 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2944 121),Z7065,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28024 ok28024)
