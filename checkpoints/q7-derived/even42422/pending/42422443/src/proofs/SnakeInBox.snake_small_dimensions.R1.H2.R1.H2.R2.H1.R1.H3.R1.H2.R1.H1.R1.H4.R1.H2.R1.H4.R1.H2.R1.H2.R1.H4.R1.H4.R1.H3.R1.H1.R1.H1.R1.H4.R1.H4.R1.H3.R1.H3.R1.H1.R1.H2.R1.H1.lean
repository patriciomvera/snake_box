import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37674 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 846751500763291656) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 8191048000041778364428) (lf 12953575585) (lf 12953575585)) (lf 1892519)) (node (node (lf 112160656171140) (lf 3473791) (lf 112160656171140) (lf 112160656171140)) (node (lf 12416589993) (lf 792721503333777440) (lf 12416589993) (lf 12416589993)) (node (lf 14966989007) (lf 6936768489915630878746) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 1261038683667218440) (lf 109964250480692) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1482805) (lf 936852084572684348) (lf 1482805) (lf 1482805)) (node (lf 123159665246360) (lf 7231916400593078714404) (lf 123159665246360) (lf 123159665246360)) (lf 139104664527069)) (node (node (lf 121508719763613) (lf 139647641436204) (lf 121508719763613) (lf 121508719763613)) (node (lf 16845856923) (lf 8707493781512778776584) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 990899676335620164) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490079))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 1062947927477813256) (lf 125905424130211) (lf 125905424130211)) (node (lf 811075) (lf 8117306059743079727116) (lf 811075) (lf 811075)) (lf 68727060930667)) (node (node (lf 792721505079361672) (lf 125357412974692) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 59927477723173) (lf 1062937480237834272) (lf 59927477723173) (lf 59927477723173)) (node (lf 1008921229187940496) (lf 8707745992987516633114) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549845)) (node (node (lf 12416458905) (lf 1135014321366990912) (lf 12416458905) (lf 12416458905)) (node (lf 516153) (lf 1112503470323793988) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 8707745998485074772004) (lf 14967070931) (lf 14967070931)) (lf 17114833089)) (node (node (lf 6375858207) (lf 1144037460319125600) (lf 6375858207) (lf 6375858207)) (node (lf 95507501207548606221221916) (lf 7674566185375712411656) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843423) (lf 8707854109065387671632) (lf 1843423) (lf 1843423)) (lf 3522863))) (node (node (node (lf 581639) (lf 3309933) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 882782500765073420) (lf 11745435815) (lf 11745435815)) (node (lf 1468229558381068294) (lf 882782497476739084) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15906668748)) (node (node (lf 12147990681) (lf 1135014318951071772) (lf 12147990681) (lf 12147990681)) (node (lf 26941189365801) (lf 936847139790258212) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 8117306070738196004896) (lf 121510330785989) (lf 121510330785989)) (lf 206716307161144)) (node (node (lf 837756402579759250) (lf 126456924340326) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 122052099489843) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 8707709976285125509168) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3547567)) (node (node (lf 53328528793629) (lf 810734797835304990) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592315) (lf 8117360100739585015816) (lf 4362592315) (lf 4362592315)) (lf 7181475939) (lf 3309885))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 720660610760835098) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1794253) (lf 6493974574551758274586) (lf 1794253) (lf 1794253)) (lf 958547)) (node (node (lf 5838725143) (lf 107214463729708) (lf 5838725143) (lf 5838725143)) (node (lf 106114751733905) (lf 135801497763888) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419007622332438) (lf 882793492593016864) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68727731888189)) (node (node (lf 10478164998020239958042) (lf 1008893187614048286) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622761) (lf 1112511168515915868) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 882808885755805756) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 123708011454621) (lf 138551887888496) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 999873890375745544) (lf 12819226783) (lf 12819226783)) (lf 15906676963) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 24741763391523) (lf 74771488727048) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557105825) (lf 6936696424625011425292) (lf 106115557105825) (lf 106115557105825)) (lf 15369576617)) (node (node (lf 18119770142) (lf 107212853870620) (lf 18119770142) (lf 18119770142)) (node (lf 12483674274) (lf 846764698862321696) (lf 12483674274) (lf 12483674274)) (node (lf 184725470445649) (lf 8117360110635189665818) (lf 184725470445649) (lf 184725470445649)) (lf 8389599349)) (node (node (lf 1253527) (lf 107214464221236) (lf 1253527) (lf 1253527)) (node (lf 11363716799950966136882) (lf 999902477677985843) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869907) (lf 8191147092427720228900) (lf 6241869907) (lf 6241869907)) (lf 2089087)) (node (node (lf 121508719730829) (lf 98965711093812) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 6936669400828223897608) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 8191291225207982391364) (lf 53332690051153) (lf 53332690051153)) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 1112477078286237708) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 7231916387398939181068) (lf 1613893) (lf 1613893)) (lf 68726792478765)) (node (node (lf 936845490254913672) (lf 13087408248) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1433647) (lf 792723697793630244) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1062934181703106586) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 32437673631771) (lf 125357748936804) (lf 32437673631771) (lf 32437673631771)) (node (lf 417815) (lf 1112510067393658948) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 1062939679261245476) (lf 16846119067) (lf 16846119067)) (lf 17047716032)) (node (node (lf 122606352326811) (lf 138548129792112) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 6493992579054663139336) (lf 106115557187765) (lf 106115557187765)) (lf 15101305041) (lf 3326257))) (node (node (node (lf 91269532549255) (lf 3408241) (lf 91269532549255) (lf 91269532549255)) (node (lf 15503515811) (lf 76973800472588) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 8707745985290935238668) (lf 114912455598217) (lf 114912455598217)) (lf 17114652847)) (node (node (lf 14295670941) (lf 107212987826206) (lf 14295670941) (lf 14295670941)) (node (lf 62126769446959) (lf 990890335318802468) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 7231916398394055458848) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 138551552344184) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 129750358917190) (lf 2023575) (lf 2023575)) (node (lf 139103053717709) (lf 8191237171017337569328) (lf 139103053717709) (lf 139103053717709)) (lf 3227913)) (node (node (lf 35736342732825) (lf 86869472018462) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 846751501434454024) (lf 4228341791) (lf 4228341791)) (lf 15504023779) (lf 3522881))) (node (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 1112496870435356698) (lf 92919941079177) (lf 92919941079177)) (node (lf 119860593524930) (lf 7674566195271317061658) (lf 119860593524930) (lf 119860593524930)) (lf 811091)) (node (node (lf 14429659287) (lf 116561319460908) (lf 14429659287) (lf 14429659287)) (node (lf 105564995960976) (lf 990888681219186736) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101255893) (lf 8707745996286051516448) (lf 15101255893) (lf 15101255893)) (lf 14020088509751603462204)) (node (node (lf 121506840682651) (lf 864783497096069160) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 1112518865097424988) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 8707746011679214305340) (lf 69825364418591) (lf 69825364418591)) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 630578722608611336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222010417) (lf 8707800026287440527368) (lf 35738222010417) (lf 35738222010417)) (lf 16443613413) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 936823494652878856) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526449) (lf 8117288045344570212364) (lf 12953526449) (lf 12953526449)) (lf 126459139653800)) (node (node (lf 114908697043081) (lf 107214061830190) (lf 114908697043081) (lf 114908697043081)) (node (lf 12483674274) (lf 1112496870838009888) (lf 12483674274) (lf 12483674274)) (node (lf 114912858284177) (lf 7674692296060883664922) (lf 114912858284177) (lf 114912858284177)) (lf 8389566565)) (node (node (lf 10805780617) (lf 109964250529850) (lf 10805780617) (lf 10805780617)) (node (lf 12685090997) (lf 1062952874139287612) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 7674692301558441803812) (lf 8255168603) (lf 8255168603)) (lf 2089211)) (node (node (lf 52229017165851) (lf 123158725263456) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 8117261021547782684680) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457348640) (lf 8707863109667572662340) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227941))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 1026913085091496068) (lf 1112479277309526028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 8191147079233580695564) (lf 125908377247941) (lf 125908377247941)) (lf 68726792429613)) (node (node (lf 5570256915) (lf 878300893584719896) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 882803944261713956) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 8191345245313766752282) (lf 51132995625029) (lf 51132995625029)) (lf 1040503)) (node (node (lf 10404368998033204142098) (lf 138551888470140) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 1112518863486812228) (lf 1515699) (lf 1515699)) (node (lf 51133398294557) (lf 8191345250811324891172) (lf 51133398294557) (lf 51133398294557)) (lf 16913268928)) (node (node (lf 122608365592731) (lf 711654510547943452) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 7674584199774221926408) (lf 139100906021021) (lf 139100906021021)) (lf 123709890896033) (lf 3408183))) (node (node (node (lf 145138219294726) (lf 3359091) (lf 145138219294726) (lf 145138219294726)) (node (lf 1384489) (lf 936825696293617676) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 1062926485121712140) (lf 1712329) (lf 1712329)) (lf 15436726446)) (node (node (lf 954862087519273106) (lf 954870334661230632) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 62126769446953) (lf 1062947929356861476) (lf 62126769446953) (lf 62126769446953)) (node (lf 2007253) (lf 8191147090228696973344) (lf 2007253) (lf 2007253)) (lf 17114833147)) (node (node (lf 51129505521691) (lf 85771571003420) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 1112510068198965328) (lf 8120639541) (lf 8120639541)) (node (lf 8265136760400524181660) (lf 999895880608301104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244301)) (node (node (lf 10625756967207516209176) (lf 1008893185466564638) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 8707709954294892953608) (lf 8523341855) (lf 8523341855)) (lf 59930162520133) (lf 3227973))) (node (node (node (lf 17985536013) (lf 3375485) (lf 17985536013) (lf 17985536013)) (node (lf 11342766217) (lf 990876586591281178) (lf 11342766217) (lf 11342766217)) (node (lf 14027432077) (lf 6493992588950267789338) (lf 14027432077) (lf 14027432077)) (lf 2056437)) (node (node (lf 14429708439) (lf 13087146028) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 1112518862144634928) (lf 434227) (lf 434227)) (node (lf 15101239497) (lf 1062937480237989920) (lf 15101239497) (lf 15101239497)) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 102264245534764) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 6051162634893771505672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 1062952873400778812) (lf 140202833862871) (lf 140202833862871)) (lf 3522841)) (node (node (lf 8265006124671624741008) (lf 1112473779482869768) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11806208975238779568160) (lf 5903651734897633214476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443547813) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 990866690986631176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1597507) (lf 6936714439023520940044) (lf 1597507) (lf 1597507)) (lf 8255283307)) (node (node (lf 97317584773257) (lf 13423370384) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538393350157) (lf 936836688792412192) (lf 33538393350157) (lf 33538393350157)) (node (lf 8265082710607389065360) (lf 882790194058133530) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852564533)) (node (node (lf 1253513) (lf 109964250579008) (lf 1253513) (lf 1253513)) (node (lf 16443220149) (lf 107760126050372) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 882795691616272420) (lf 14967087323) (lf 14967087323)) (lf 17114587327)) (node (node (lf 2080595991) (lf 138551888052348) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311917) (lf 6493974564656153624584) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 999920069864292422) (lf 123710025212113) (lf 123710025212113)) (lf 3457321))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 846775145632071692) (lf 3154452519) (lf 3154452519)) (node (lf 8412670170696942895236) (lf 7674692288364302270476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429788193594314358828)) (node (node (lf 1728659) (lf 107212853051420) (lf 1728659) (lf 1728659)) (node (lf 12819243183) (lf 98417297113124) (lf 12819243183) (lf 12819243183)) (node (lf 1531287651155091524) (lf 6936714450018637217824) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 2023655)) (node (node (lf 102815008792731) (lf 1135030264486920288) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 135803645329478) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 846773491667009584) (lf 68725718556701) (lf 68725718556701)) (lf 3252619)) (node (node (lf 999903581619609750) (lf 864776894657429532) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100905971869) (lf 6936768480020026228744) (lf 139100905971869) (lf 139100905971869)) (lf 1843361) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3539315) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 999897532962947084) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 8191345237617185357836) (lf 876635) (lf 876635)) (lf 202317723697200)) (node (node (lf 1677910035) (lf 107213658914856) (lf 1677910035) (lf 1677910035)) (node (lf 11216124835161333661736) (lf 846773494955343920) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 7674692299359418548256) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 33537319477261) (lf 86871082631198) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 1112511167710609488) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976408625308) (lf 8707800048277673082928) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162383)) (node (node (lf 123705863954577) (lf 123152819290156) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 8191237149027105013768) (lf 17114341567) (lf 17114341567)) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 85771571798148) (lf 3359103) (lf 85771571798148) (lf 85771571798148)) (node (lf 101716168319113) (lf 806234503990509600) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 7674584209669826576410) (lf 15906611405) (lf 15906611405)) (lf 2056439)) (node (node (lf 18143619768329) (lf 107214061568046) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 103358791122995) (lf 1482931) (lf 1482931)) (node (lf 123159665344712) (lf 8191345248612301635616) (lf 123159665344712) (lf 123159665344712)) (lf 16980549821)) (node (node (lf 12684894365) (lf 123154966773804) (lf 12684894365) (lf 12684894365)) (node (lf 12685107355) (lf 630578719320277000) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579551) (lf 8191345264005464424508) (lf 140202699579551) (lf 140202699579551)) (lf 3277083)) (node (node (lf 6644080675) (lf 738665109102297096) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421873) (lf 7231817308207136849932) (lf 106115691421873) (lf 106115691421873)) (lf 9003074083391570215076) (lf 3490133))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 846775145363636232) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 8707556834106585333772) (lf 106115557171377) (lf 106115557171377)) (lf 15504023753)) (node (node (lf 148437157003270) (lf 3506559) (lf 148437157003270) (lf 148437157003270)) (node (lf 11879653513) (lf 1112485875721568288) (lf 11879653513) (lf 11879653513)) (node (lf 1712335) (lf 7231916395095520575514) (lf 1712335) (lf 1712335)) (lf 1728691)) (node (node (lf 1261038684137005064) (lf 1008913530995081268) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 33538930286629) (lf 1112503469786923068) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159531028632) (lf 792723699068698660) (lf 123159531028632) (lf 123159531028632)) (lf 139104664395965)) (node (node (lf 12684861581) (lf 864786795630952494) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 5903651732698609958920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 999906875724578884) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 1112518859460280328) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 8191093036038052151308) (lf 1614019) (lf 1614019)) (lf 62129722712109)) (node (node (lf 936836693155217544) (lf 126456924602470) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 59926403915789) (lf 1062947929088426016) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 936833390257684506) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 12416393353) (lf 116561655914580) (lf 12416393353) (lf 12416393353)) (node (lf 466983) (lf 990899676335603763) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 936838887815823396) (lf 16846151899) (lf 16846151899)) (lf 17114603713)) (node (node (lf 86441664369572614550798358) (lf 125353990226020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687708) (lf 8117288043145546956808) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15101321377) (lf 8707863116264642429008) (lf 15101321377) (lf 15101321377)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 11342766215) (lf 1112496869495832588) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504384708614) (lf 7674728317161321299980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16913375436)) (node (node (lf 14295474329) (lf 878304192522305566) (lf 14295474329) (lf 14295474329)) (node (lf 62125695688749) (lf 936838890433151012) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832804051) (lf 8191093047033168429088) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 981871590655615122) (lf 1135033563021803622) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 122057803939910) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 882802288686039088) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3383707)) (node (node (lf 35736342749209) (lf 109961766338590) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 8191147077034557440008) (lf 4362592303) (lf 4362592303)) (lf 6778806307) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145800) (lf 738675004706947098) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695939) (lf 6936696432321592819738) (lf 1695939) (lf 1695939)) (lf 958515)) (node (node (lf 10268893331) (lf 107214866432044) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912512144) (lf 936845484885434416) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967038163) (lf 7674728328156437577760) (lf 14967038163) (lf 14967038163)) (lf 68726792364093)) (node (node (lf 10805813403) (lf 86871083188254) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 1062970465587003443) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 7674728343549600366652) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 106113677861009) (lf 98417297514532) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 1062924286098456584) (lf 17114325167) (lf 17114325167)) (lf 15369789637) (lf 3195211)))) (node (node (node (node (lf 1161964990027153414) (lf 3277149) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 55528088969251) (lf 98415418064904) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953559217) (lf 7231844329804901122060) (lf 12953559217) (lf 12953559217)) (lf 15436906696)) (node (node (lf 148437157003270) (lf 107212988088350) (lf 148437157003270) (lf 148437157003270)) (node (lf 1425570) (lf 1112492472791433248) (lf 1425570) (lf 1425570)) (node (lf 22549364817) (lf 8707655920994969059354) (lf 22549364817) (lf 22549364817)) (lf 8121131109)) (node (node (lf 88520954929289) (lf 107214464286772) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716797751741530148) (lf 999902479355985980) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8255152219) (lf 8707655926492527198244) (lf 8255152219) (lf 8255152219)) (lf 1720444884832141374)) (node (node (lf 8117414157133615939724) (lf 1008908580776837178) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 7231817306008113594376) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 8707800059272789360708) (lf 53332690051105) (lf 53332690051105)) (lf 3391779))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 125906229436549) (lf 738667308125552652) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459221260487139394) (lf 792710504929165324) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 138551552508028) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 792723702357032996) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8117504225823265783834) (lf 14698586323) (lf 14698586323)) (lf 1135041811574325428)) (node (node (lf 50029859676187) (lf 126457260564582) (lf 50029859676187) (lf 50029859676187)) (node (lf 516135) (lf 999906881429028932) (lf 516135) (lf 516135)) (node (lf 9224371956933029675162) (lf 8117504231320823922724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139654889996480)) (node (node (lf 122606352326807) (lf 900805697581842456) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187741) (lf 6936714436824497684488) (lf 106115557187741) (lf 106115557187741)) (lf 1843421) (lf 3391797))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 135799081844748) (lf 11745419399) (lf 11745419399)) (node (lf 1646789) (lf 936825693676290060) (lf 1646789) (lf 1646789)) (lf 17114456239)) (node (node (lf 14295670917) (lf 107213658357800) (lf 14295670917) (lf 14295670917)) (node (lf 35737416605737) (lf 990882085961695268) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810645) (lf 792721500045443104) (lf 1810645) (lf 1810645)) (lf 8523833451)) (node (node (lf 1286173) (lf 1026904287588679704) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 135805524607046) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 8707746005082144538672) (lf 139103053717661) (lf 139103053717661)) (lf 3326217)) (node (node (lf 53328528777241) (lf 1134993975837818910) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 7674692286165279014920) (lf 8523341883) (lf 8523341883)) (lf 15369789603) (lf 3547567))) (node (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766245) (lf 84667093377050) (lf 11342766245) (lf 11342766245)) (node (lf 14027432133) (lf 8117288053041151606810) (lf 14027432133) (lf 14027432133)) (lf 811059)) (node (node (lf 10671546515) (lf 123158389325868) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 990888683031461936) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150857) (lf 936836688792567840) (lf 14430150857) (lf 14430150857)) (lf 16980599021)) (node (node (lf 10537361549) (lf 109962438246440) (lf 10537361549) (lf 10537361549)) (node (lf 864792845361676440) (lf 1112518865231642718) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12913288357932669026390) (lf 936852081955356732) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 1112466082901360648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222010401) (lf 8191345235418162102280) (lf 35738222010401) (lf 35738222010401)) (lf 15906676933) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 936847137911209992) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953526433) (lf 8191075021639542636556) (lf 12953526433) (lf 12953526433)) (lf 15436677288)) (node (node (lf 97317584773261) (lf 107214464483380) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538393350181) (lf 87965628260384) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 8117414153830718210074) (lf 123709085556881) (lf 123709085556881)) (lf 8389566549)) (node (node (lf 12416458905) (lf 963877535123947578) (lf 12416458905) (lf 12416458905)) (node (lf 12416622757) (lf 1112518862949941308) (lf 12416622757) (lf 12416622757)) (node (lf 6376087579) (lf 8117414159328276348964) (lf 6376087579) (lf 6376087579)) (lf 17114816735)) (node (node (lf 2214846487) (lf 125357748519012) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860061) (lf 8191047997842755108872) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457250336) (lf 990906273405468742) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3506535) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 792710503654096908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 8707655913298387664908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13429734148749317144620)) (node (node (lf 10109185075051814371347) (lf 109964250251288) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12819243183) (lf 882795694904606756) (lf 12819243183) (lf 12819243183)) (node (lf 64327672045637) (lf 8707854079378573721626) (lf 64327672045637) (lf 64327672045637)) (lf 974951)) (node (node (lf 10404369013426501156891) (lf 139651400097918) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 114354578571315) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 8707854084876131860516) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)) (node (node (lf 855771900802187414) (lf 711654511084814364) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557138589) (lf 8117306057544056471560) (lf 106115557138589) (lf 106115557138589)) (lf 15101304993) (lf 3424567))) (node (node (node (lf 145138219417609) (lf 3391859) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 1112503466565697548) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 8117504218126684389388) (lf 14027399305) (lf 14027399305)) (lf 17047339182)) (node (node (lf 954862087250788484) (lf 1008913530189774888) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11215908654132681343016) (lf 1062939679999754276) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206597) (lf 8707655924293503942688) (lf 134705007206597) (lf 134705007206597)) (lf 16980599003)) (node (node (lf 33537051025421) (lf 109961632940060) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 999913472794427443) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344028) (lf 1062946276331012144) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260685)) (node (node (lf 88521357631633) (lf 92366493286440) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 882780298453483528) (lf 12953575611) (lf 12953575611)) (lf 55531981545509) (lf 3260741))) (node (node (node (lf 147337511141389) (lf 3391869) (lf 147337511141389) (lf 147337511141389)) (node (lf 101716705222821) (lf 1062934181702950938) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738501) (lf 6936714446720102334490) (lf 14832738501) (lf 14832738501)) (lf 2007267)) (node (node (lf 14429642887) (lf 13087211564) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 882808885621522483) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 8117504229121800667168) (lf 15101239449) (lf 15101239449)) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 105562780467244) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819341499) (lf 6493884492663606050824) (lf 12819341499) (lf 12819341499)) (node (lf 123710025162911) (lf 8117504244514963456060) (lf 123710025162911) (lf 123710025162911)) (lf 3162395)) (node (node (lf 8265006124671490523280) (lf 720650710592782344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11806208975238779502624) (lf 6051225687487578062860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15369543845) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 10773348927599102173218) (lf 990890333439754248) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 565315) (lf 7231862344203410636812) (lf 565315) (lf 565315)) (lf 1630370142566047842)) (node (node (lf 114909770817673) (lf 116561319952468) (lf 114909770817673) (lf 114909770817673)) (node (lf 59927477755949) (lf 1112503467907874848) (lf 59927477755949) (lf 59927477755949)) (node (lf 941365585509941392) (lf 7674728324857902694426) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852433461)) (node (node (lf 1515673) (lf 1026927930309902400) (lf 1515673) (lf 1515673)) (node (lf 16443154597) (lf 936856480001851443) (lf 16443154597) (lf 16443154597)) (node (lf 14832853203) (lf 7674728330355460833316) (lf 14832853203) (lf 14832853203)) (lf 17114816735)) (node (node (lf 4228112411) (lf 117657408766038) (lf 4228112411) (lf 4228112411)) (node (lf 68723570810925) (lf 6936696422425988169736) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 1062970465587003462) (lf 15101321437) (lf 15101321437)) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 1112492471449255948) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 8117414146134136815628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127590605)) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 1433767) (lf 90167940005924) (lf 1433767) (lf 1433767)) (node (lf 14832804051) (lf 7231862355198526914592) (lf 14832804051) (lf 14832804051)) (lf 2023639)) (node (node (lf 102814874558611) (lf 1035953271707844708) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466535) (lf 120952453644339) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 7674692308155511570480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326211)) (node (node (lf 999903581552459926) (lf 1134992876326191132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044787683484) (lf 7231916385199915925512) (lf 864795044787683484) (lf 864795044787683484)) (lf 15101206689) (lf 3391803))) (node (node (node (lf 110512261111943) (lf 3195253) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833158153) (lf 1112511163147206668) (lf 31338833158153) (lf 31338833158153)) (node (lf 181426532859970) (lf 8707854071681992327180) (lf 181426532859970) (lf 181426532859970)) (lf 202317723467824)) (node (node (lf 2080579607) (lf 107213658980392) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 1112496871911751728) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 8117414157129253093408) (lf 52232641470535) (lf 52232641470535)) (lf 1144052860663316666)) (node (node (lf 51129505521677) (lf 810734804009386014) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 1062963868517138483) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 8191345257408394657840) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 88521223381137) (lf 8053981228) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325103) (lf 8707745983091911983112) (lf 12819325103) (lf 12819325103)) (lf 64328208785445) (lf 3211591))) (node (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524453) (lf 738678307805233184) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 8117306067439661121562) (lf 14832738445) (lf 14832738445)) (lf 2023651)) (node (node (lf 31338296188937) (lf 1135014320159031342) (lf 31338296188937) (lf 31338296188937)) (node (lf 1532083) (lf 135802303070268) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 8707854082677108604960) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980484317)) (node (node (lf 14832378013) (lf 9664593964) (lf 14832378013) (lf 14832378013)) (node (lf 16845873339) (lf 7674476113383164837896) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 8707854098070271393852) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326235)) (node (node (lf 10699552943005363372067) (lf 806234502379896840) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575613) (lf 693631313126834188) (lf 12953575613) (lf 12953575613)) (lf 1892455) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 1859747) (lf 1112492471180820488) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 6051252709085342334988) (lf 106115557171361) (lf 106115557171361)) (lf 15504023721)) (node (node (lf 18119639046) (lf 3539327) (lf 18119639046) (lf 18119639046)) (node (lf 12416524425) (lf 846764694902824992) (lf 12416524425) (lf 12416524425)) (node (lf 1827023) (lf 792718201510559770) (lf 1827023) (lf 1827023)) (lf 9224480056518695862450)) (node (node (lf 10805780631) (lf 1026927929504596020) (lf 10805780631) (lf 10805780631)) (node (lf 64325255864357) (lf 990895278289027123) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 7674638258362913259556) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 14832345229) (lf 95667176210478) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 6051225685288554807304) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 1062957271447289924) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (node (lf 99517145063557) (lf 1112473779751305228) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 8707601870102859120652) (lf 1728707) (lf 1728707)) (lf 68726792478821)) (node (node (lf 936845489248239752) (lf 9664593987) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 59927477723149) (lf 1062937480976498720) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107603027) (lf 990876586591436826) (lf 6107603027) (lf 6107603027)) (lf 16443547861)) (node (node (lf 1269787) (lf 117661167542358) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 990899682174271556) (lf 466967) (lf 466967)) (node (lf 14967070875) (lf 990882084149575716) (lf 14967070875) (lf 14967070875)) (lf 16980385985)) (node (node (lf 88521357615255) (lf 1135032460087623780) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 8191075019440519381000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321425) (lf 8707863122861712195676) (lf 15101321425) (lf 15101321425)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 76970511982604) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 8117450174931155845132) (lf 14027399365) (lf 14027399365)) (lf 138554371768524)) (node (node (lf 12147957893) (lf 109964250300446) (lf 12147957893) (lf 12147957893)) (node (lf 35737416622121) (lf 1112503468176310308) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 8707601881097975398432) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 13087211632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 135804584968262) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 7674728336952530599984) (lf 139103053766869) (lf 139103053766869)) (lf 3178761)) (node (node (lf 53328528793625) (lf 1026907583170314270) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 8707655911099364409352) (lf 4362592287) (lf 4362592287)) (lf 7181492323) (lf 3375425))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218129416) (lf 846775146571595802) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1794255) (lf 7231844337501482516506) (lf 1794255) (lf 1794255)) (lf 1007699)) (node (node (lf 10671562903) (lf 107215269134380) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961000) (lf 936845487502917680) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967038103) (lf 8117450185926272122912) (lf 14967038103) (lf 14967038103)) (lf 14020088513050675347516)) (node (node (lf 88521223397517) (lf 783718703803252776) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 1062970470351863900) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 8117450201319434911804) (lf 69825498701855) (lf 69825498701855)) (lf 3358995)) (node (node (lf 123708011454617) (lf 16576462899) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 8117504215927661133832) (lf 17114325151) (lf 17114325151)) (lf 15369789605) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 74774777217032) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953559201) (lf 720652910891106316) (lf 12953559201) (lf 12953559201)) (lf 15436906664)) (node (node (lf 88520417976457) (lf 107213659177000) (lf 88520417976457) (lf 88520417976457)) (node (lf 1523886) (lf 882793492458659872) (lf 1523886) (lf 1523886)) (node (lf 22549495889) (lf 7231970438291049119770) (lf 22549495889) (lf 22549495889)) (lf 8121131093)) (node (node (lf 10805780631) (lf 1135014320561684532) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950764785700) (lf 1062952873400696883) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6241869851) (lf 7231970443788607258660) (lf 6241869851) (lf 6241869851)) (lf 1720444884563509310)) (node (node (lf 1302559) (lf 105562780860480) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 693629114103578632) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 8191345268403510935620) (lf 53332689952801) (lf 53332689952801)) (lf 3457315))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 810740302977712260) (lf 806234502648332300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 178126521409602) (lf 7674638245168773726220) (lf 178126521409602) (lf 178126521409602)) (lf 62129722662957)) (node (node (lf 1204243) (lf 139651064135806) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 846766897885577252) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 8191291202118238208026) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023543)) (node (node (lf 50029859659795) (lf 13423370352) (lf 50029859659795) (lf 50029859659795)) (node (lf 974871) (lf 1112511166905303108) (lf 974871) (lf 974871)) (node (lf 1810525) (lf 8191291207615796346916) (lf 1810525) (lf 1810525)) (lf 139654889996480)) (node (node (lf 122608365609119) (lf 711654505984540700) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 7231862342004387381256) (lf 139101174472891) (lf 139101174472891)) (lf 15101304993) (lf 3506485))) (node (node (node (lf 1188972293469052934) (lf 3457393) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15503581351) (lf 936825693676134412) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 990868890010042380) (lf 13490495625) (lf 13490495625)) (lf 17047535822)) (node (node (lf 810733705035399300) (lf 878300894658461736) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62125695672361) (lf 1112510065246175268) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416773) (lf 7674638256163890004000) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 18143888236557) (lf 711654512695427100) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 990906273405468723) (lf 4362543157) (lf 4362543157)) (node (lf 139103053652125) (lf 936845484885590064) (lf 139103053652125) (lf 139103053652125)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 7084360459103108497438) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 8117414143935113560072) (lf 4228243487) (lf 4228243487)) (lf 1035953273856082082) (lf 3178821))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 936833390257528858) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832771277) (lf 8191075029336124031002) (lf 14832771277) (lf 14832771277)) (lf 111830139851395718072385586)) (node (node (lf 14429642899) (lf 125357412614188) (lf 14429642899) (lf 14429642899)) (node (lf 105564995911824) (lf 1112510066051481648) (lf 105564995911824) (lf 105564995911824)) (node (lf 14430150809) (lf 990879885126320160) (lf 14430150809) (lf 14430150809)) (lf 16980599005)) (node (node (lf 12684861595) (lf 92368641327144) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520478) (lf 990895278289109052) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3473689)) (node (node (lf 8265006124671624773784) (lf 693629112828510216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221944865) (lf 8707854069482969071624) (lf 35738221944865) (lf 35738221944865)) (lf 15906676901) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 936823497270362120) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953460897) (lf 8707583855704349605900) (lf 12953460897) (lf 12953460897)) (lf 15302459560)) (node (node (lf 114909770817677) (lf 107214867136570) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941055082509) (lf 87968916750368) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 8191201130125690634266) (lf 123709085524113) (lf 123709085524113)) (lf 8389566517)) (node (node (lf 1319065) (lf 1008913531397734458) (lf 1319065) (lf 1319065)) (node (lf 12685058213) (lf 107756837699635) (lf 12685058213) (lf 12685058213)) (node (lf 6107586587) (lf 8191201135623248773156) (lf 6107586587) (lf 6107586587)) (lf 2089183)) (node (node (lf 4228128799) (lf 13422952560) (lf 4228128799) (lf 4228128799)) (node (lf 35738221977645) (lf 8707556831907562078216) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585320401323032608) (lf 999913472794427462) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 792710508217499660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 7231970430594467725324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13429788193594314407980)) (node (node (lf 1237139) (lf 107212585173016) (lf 1237139) (lf 1237139)) (node (lf 1450159) (lf 1112496871106445348) (lf 1450159) (lf 1450159)) (node (lf 1531287651155091538) (lf 8707863086577828479002) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 974935)) (node (node (lf 10404369013426366930962) (lf 116561319690324) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 114361222430790) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 8707863092075386617892) (lf 53332555767837) (lf 53332555767837)) (lf 3195139)) (node (node (lf 999887088878043286) (lf 9297870667660967264284) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139101174472885) (lf 8191093033839028895752) (lf 139101174472885) (lf 139101174472885)) (lf 1843409) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 990890333708189708) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8191291194421656813580) (lf 14027399305) (lf 14027399305)) (lf 139653413453998)) (node (node (lf 954862087519223940) (lf 1026927928699289640) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11216124826914795126824) (lf 1112518861339328548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832804037) (lf 7231970441589584003104) (lf 14832804037) (lf 14832804037)) (lf 16980598971)) (node (node (lf 51129237069837) (lf 85771571560476) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 999913478498795600) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811278492) (lf 8117504237917893689392) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3293453)) (node (node (lf 88521357598865) (lf 98963563118636) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575599) (lf 7674728314962298044424) (lf 12953575599) (lf 12953575599)) (lf 64328745918533) (lf 3293509))) (node (node (node (lf 147337511141389) (lf 3416479) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318121808009) (lf 1062934182441615386) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480325) (lf 7231862351899992031258) (lf 15906480325) (lf 15906480325)) (lf 2007251)) (node (node (lf 7895918115861830975622) (lf 138551552344108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 882808889044140092) (lf 417827) (lf 417827)) (node (lf 14295834777) (lf 8191291205416773091360) (lf 14295834777) (lf 14295834777)) (lf 16980549869)) (node (node (lf 121508719730843) (lf 13422952492) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 6936606350433440595976) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 8191291220809935880252) (lf 140202699612375) (lf 140202699612375)) (lf 3195163)) (node (node (lf 1335331) (lf 720650715156185096) (lf 1335331) (lf 1335331)) (node (lf 11806208975238511067168) (lf 6493947545257412608012) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 130307497435301) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 1112510063367127048) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 738667309400621068) (lf 581699) (lf 581699)) (lf 1941613)) (node (node (lf 114910844559497) (lf 117660831580246) (lf 114910844559497) (lf 114910844559497)) (node (lf 59926672416781) (lf 990879885126164512) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322190992) (lf 8117450182627737239578) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 112434676557187076642734132)) (node (node (lf 101715631349897) (lf 105560633008192) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002857885867424759972) (lf 936856486645727300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 8117450188125295378468) (lf 16846135515) (lf 16846135515)) (lf 17114587327)) (node (node (lf 6375596059) (lf 123154966904928) (lf 6375596059) (lf 6375596059)) (node (lf 68723570810909) (lf 7231844327605877866504) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 1062971565098647622) (lf 123710025212065) (lf 123710025212065)) (lf 3391789))) (node (node (node (lf 188423) (lf 3195245) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 882782497342382092) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387742274) (lf 8191201122429109239820) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 138554371768524)) (node (node (lf 14161240211) (lf 878304192388087836) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 135800692457508) (lf 1564847) (lf 1564847)) (node (lf 14295916741) (lf 738678304516898848) (lf 14295916741) (lf 14295916741)) (lf 206716307161204)) (node (node (lf 120409073885339) (lf 125357412712548) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466519) (lf 120954265763910) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 8117414165925346115632) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3416479)) (node (node (lf 1318945) (lf 6862999529118679597084) (lf 1318945) (lf 1318945)) (node (lf 1135012671898730652) (lf 792708305905909768) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1859683) (lf 3522875))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 1112518859728715788) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695949) (lf 8707863078881247084556) (lf 1695949) (lf 1695949)) (lf 1657386792527724592)) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 97318524493969) (lf 96761721282608) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641372183) (lf 8191201133424225517600) (lf 52232641372183) (lf 52232641372183)) (lf 2072701)) (node (node (lf 51131384602653) (lf 954849992085504030) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639513) (lf 1062963869255565392) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034775) (lf 8707854091473201627184) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 106113677893777) (lf 138546787516460) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 936823494653034504) (lf 12819325087) (lf 12819325087)) (lf 13134604257418382426180) (lf 3227975))) (node (node (node (lf 112159850864772) (lf 3408255) (lf 112159850864772) (lf 112159850864772)) (node (lf 11342749833) (lf 1112479278651703328) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 8191093043734633545754) (lf 15906480269) (lf 15906480269)) (lf 2056419)) (node (node (lf 1261025489527685128) (lf 878304193998700596) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1466531) (lf 936852081955274803) (lf 1466531) (lf 1466531)) (node (lf 123159665344664) (lf 8707863089876363362336) (lf 123159665344664) (lf 123159665344664)) (lf 16980484285)) (node (node (lf 103914654638221) (lf 9664659500) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 8117197971152999383048) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 8707863105269526151228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375389)) (node (node (lf 11208532131) (lf 738665113665699848) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 7674539165976971395084) (lf 106115691323553) (lf 106115691323553)) (lf 1612353544697692198) (lf 3408215))))) (node (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1112496869227397128) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 6493974566855176880140) (lf 12953559225) (lf 12953559225)) (lf 15503794345)) (node (node (lf 18119770118) (lf 107212585435160) (lf 18119770118) (lf 18119770118)) (node (lf 6789194545579406164104) (lf 846775146974248992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 7674638252865355120666) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 10268893321) (lf 1035935128759353396) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 1112510066856788028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 8117360116132747804708) (lf 6376104027) (lf 6376104027)) (lf 9335178535360133824700)) (node (node (lf 14832607389) (lf 1026919680751468596) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026805) (lf 6493947543058389352456) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 8117504248913009967172) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 806232303625043980) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 6936768482219049484300) (lf 1859779) (lf 1859779)) (lf 59930565189677)) (node (node (lf 936845490254913676) (lf 13087408240) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11068532865974057410596) (lf 1112518861070893088) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 5704933395) (lf 999883785980395546) (lf 5704933395) (lf 5704933395)) (lf 16443547829)) (node (node (lf 17044376608787) (lf 123158725681248) (lf 17044376608787) (lf 17044376608787)) (node (lf 417831) (lf 990899678147739716) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 999889283538534436) (lf 14698569883) (lf 14698569883)) (lf 17047716064)) (node (node (lf 105014166282395) (lf 9664659568) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 8707583853505326350344) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15101321377) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 11745419427) (lf 98415686500364) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 8191237151226128269324) (lf 14027399365) (lf 14027399365)) (lf 17114652879)) (node (node (lf 14295670937) (lf 86868935335966) (lf 14295670937) (lf 14295670937)) (node (lf 62125695688745) (lf 990882084149420068) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 6936768493214165762080) (lf 14832804037) (lf 14832804037)) (lf 8389615723)) (node (node (lf 981886983818403986) (lf 138551552344176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 129749620408371) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 8117450194722365145136) (lf 139103322218653) (lf 139103322218653)) (lf 3211529)) (node (node (lf 53330676293663) (lf 86868935147550) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 7231970428395444469768) (lf 8523358271) (lf 8523358271)) (lf 7181459491) (lf 3440961))) (node (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1112492472388780058) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 720660607472500762) (lf 1794243) (lf 1794243)) (lf 1007667)) (node (node (lf 10268893319) (lf 13423370284) (lf 10268893319) (lf 10268893319)) (node (lf 97318457376912) (lf 1112503468981616688) (lf 97318457376912) (lf 97318457376912)) (node (lf 1108007568553951382) (lf 8191237162221244547104) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020088513050138345532)) (node (node (lf 103914654638235) (lf 810740301567524904) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 1062970466325332060) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 8191237177614407335996) (lf 52232909938719) (lf 52232909938719)) (lf 3391763)) (node (node (lf 123708011454609) (lf 630578718045208584) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 8191291192222633558024) (lf 1581121) (lf 1581121)) (lf 125909316706469) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 135798813409288) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 7674566187574735667212) (lf 106115288670369) (lf 106115288670369)) (lf 126459139653800)) (node (node (lf 97316510998665) (lf 13087408172) (lf 97316510998665) (lf 97316510998665)) (node (lf 1523874) (lf 882793495881351200) (lf 1523874) (lf 1523874)) (node (lf 184725470445649) (lf 846761397039104026) (lf 184725470445649) (lf 184725470445649)) (lf 8121131061)) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 103916265447589) (lf 1062952878165819452) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087635) (lf 846766894597242916) (lf 6376087635) (lf 6376087635)) (lf 14093884496544902398014)) (node (node (lf 2214846491) (lf 116561655496788) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 7674539163777948139528) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 8707854102468317904964) (lf 53332555735073) (lf 53332555735073)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682362613922) (lf 738667312688955404) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 178127595151426) (lf 8117360102938608271372) (lf 178127595151426) (lf 178127595151426)) (lf 68727060930605)) (node (node (lf 1812127763) (lf 107212584615960) (lf 1812127763) (lf 1812127763)) (node (lf 1360121175547961382) (lf 882795691481915428) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1744981) (lf 8707800036183045177370) (lf 1744981) (lf 1744981)) (lf 991351)) (node (node (lf 10404224882845128286226) (lf 13423370360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 1062957276212330564) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555817045) (lf 8707800041680603316260) (lf 53332555817045) (lf 53332555817045)) (lf 17047486656)) (node (node (lf 122606218076311) (lf 8264852999531353325596) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021045) (lf 738665110377365512) (lf 139100906021045) (lf 139100906021045)) (lf 15101305041) (lf 3359031))) (node (node (node (lf 145137145552902) (lf 3482023) (lf 145137145552902) (lf 145137145552902)) (node (lf 8486285992611741450374) (lf 936847138179645452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 999876089399001100) (lf 13490495625) (lf 13490495625)) (lf 17047535790)) (node (node (lf 954848893111255172) (lf 109964250382376) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62126769446957) (lf 1062939679261089828) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745093) (lf 8117360113933724549152) (lf 1745093) (lf 1745093)) (lf 8255266875)) (node (node (lf 33537319477275) (lf 756690508969213980) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 990906279244038224) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344076) (lf 990888681219342384) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 109961766895646) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 8191201120230085984264) (lf 8523341871) (lf 8523341871)) (lf 1876069) (lf 3195205))) (node (node (node (lf 17985404941) (lf 3219847) (lf 17985404941) (lf 17985404941)) (node (lf 11879653543) (lf 1112503467505221658) (lf 11879653543) (lf 11879653543)) (node (lf 15906513101) (lf 8707583863400931000346) (lf 15906513101) (lf 15906513101)) (lf 2023669)) (node (node (lf 10671546503) (lf 126456924258348) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 999895880608145456) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 999887084515278880) (lf 15101255833) (lf 15101255833)) (lf 16980598973)) (node (node (lf 14832345243) (lf 98965710602284) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751533025091634) (lf 5903588682303826657288) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12913288357932669026334) (lf 999902477678067772) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3490073)) (node (node (lf 8265006124671624773776) (lf 806229004821676040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11806208975238779568176) (lf 8707863076682223829000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443547845) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 10773132750418941878306) (lf 1112503466297262088) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7121298999747529801888) (lf 6493992581253686394892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7315742819)) (node (node (lf 114910844559501) (lf 107215269789760) (lf 114910844559501) (lf 114910844559501)) (node (lf 59926672416805) (lf 135800424022048) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322191048) (lf 8707709964190497603610) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 7852564565)) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 134702859460773) (lf 107764152582212) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255135771) (lf 8707709969688055742500) (lf 8255135771) (lf 8255135771)) (lf 2089151)) (node (node (lf 6375612447) (lf 13422952568) (lf 6375612447) (lf 6375612447)) (node (lf 68723839311925) (lf 6051252706886319079432) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 1062963868517138502) (lf 15101321437) (lf 15101321437)) (lf 3408169))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613892) (lf 1112485874379390988) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 846753700457709580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429788191944845590572)) (node (node (lf 1269907) (lf 1135014318682636312) (lf 1269907) (lf 1269907)) (node (lf 11879702695) (lf 90164651515940) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304900) (lf 6493992592248802672672) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2089207)) (node (node (lf 10404369013426501148690) (lf 1135024766928781398) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023609) (lf 114357195898950) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 7231970450385677025328) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 999903581619609754) (lf 900812294920142876) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472861) (lf 8707601867903835865096) (lf 139101174472861) (lf 139101174472861)) (lf 15101206689) (lf 3522871))) (node (node (node (lf 92918464454791) (lf 3506547) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 1112510063635562508) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646729) (lf 8707800028486463782924) (lf 1646729) (lf 1646729)) (lf 62129722499121)) (node (node (lf 954862087519273092) (lf 1035935127954047016) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11216124835161333678124) (lf 846773490995847216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443416773) (lf 846764695573987360) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 51131384569883) (lf 85771571626012) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 999913474472263760) (lf 8120705081) (lf 8120705081)) (node (lf 9298154428528259072156) (lf 8191291214212866113584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326221)) (node (node (lf 106113677910161) (lf 109964048203820) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 8117450172732132589576) (lf 12953575583) (lf 12953575583)) (lf 64328745918501) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653541) (lf 738678303241830432) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 738675005982015514) (lf 13758931085) (lf 13758931085)) (lf 2007219)) (node (node (lf 1253401) (lf 109964250431534) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 1112496872717058108) (lf 417811) (lf 417811)) (node (lf 15101141145) (lf 8707800039481580060704) (lf 15101141145) (lf 15101141145)) (lf 16980549853)) (node (node (lf 10805813389) (lf 116557896908844) (lf 10805813389) (lf 10805813389)) (node (lf 138001528627387) (lf 7231754255613330292744) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 8707800054874742849596) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 2617548835) (lf 1112477078017802248) (lf 2617548835) (lf 2617548835)) (node (lf 11806208974138999439392) (lf 6936669403027247153164) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 134705543946405) (lf 3473749)))) (node (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370633253) (lf 999873890375589896) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 680003) (lf 7674584201973245181964) (lf 680003) (lf 680003)) (lf 62129722712165)) (node (node (lf 114910844690577) (lf 123158389719136) (lf 114910844690577) (lf 114910844690577)) (node (lf 33538124849165) (lf 1112510064977739808) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229322158224) (lf 8191237158922709663770) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980549861)) (node (node (lf 10805780617) (lf 107215269527616) (lf 10805780617) (lf 10805780617)) (node (lf 466995) (lf 936856482619195460) (lf 466995) (lf 466995)) (node (lf 14832853147) (lf 8191237164420267802660) (lf 14832853147) (lf 14832853147)) (lf 17114833121)) (node (node (lf 6375596055) (lf 123154966970464) (lf 6375596055) (lf 6375596055)) (node (lf 68723570745373) (lf 720650711867850760) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321425) (lf 8191345275000580702288) (lf 15101321425) (lf 15101321425)) (lf 3440943))) (node (node (node (lf 319495) (lf 3244397) (lf 319495) (lf 319495)) (node (lf 11342766243) (lf 882803942651101196) (lf 11342766243) (lf 11342766243)) (node (lf 1468220762288046086) (lf 8707709956493916209164) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 16913375460)) (node (node (lf 12147957907) (lf 109964250284060) (lf 12147957907) (lf 12147957907)) (node (lf 1450033) (lf 936838887815667748) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 7674584212968361459744) (lf 1745107) (lf 1745107)) (lf 1693419988264583224)) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 135804450734150) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 8191201142220318539824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3514795)) (node (node (lf 18144022470681) (lf 109961632677916) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671898681500) (lf 7674638242969750470664) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 6913040483) (lf 3195197))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724719606218145828) (lf 720660606197432346) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 6051252716781923729434) (lf 1679555) (lf 1679555)) (lf 1007733)) (node (node (lf 2080563219) (lf 107214061027372) (lf 2080563219) (lf 2080563219)) (node (lf 106114751783057) (lf 96765009772592) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 8707709967489032486944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727732019293)) (node (node (lf 51131384569869) (lf 963857191340261406) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526453) (lf 1112518864292118608) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 8707863098672456384560) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 123705863938193) (lf 1008916280579457088) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 990866690986786824) (lf 17114325179) (lf 17114325179)) (lf 13134604257418382426148) (lf 3342663))) (node (node (node (lf 112160656195725) (lf 3441023) (lf 112160656195725) (lf 112160656195725)) (node (lf 101716705222793) (lf 792721498770374688) (lf 101716705222793) (lf 101716705222793)) (node (lf 8707854109071898083468) (lf 8707601877799440515098) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056371)) (node (node (lf 1261038684137005078) (lf 878307492533633076) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 936852088599216188) (lf 1466515) (lf 1466515)) (node (lf 117661972889752) (lf 6936768495413189017636) (lf 117661972889752) (lf 117661972889752)) (lf 16980353213)) (node (node (lf 121506840682637) (lf 138548129792044) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 8190984947447971807240) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 936856480001867844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3440927)) (node (node (lf 1351843) (lf 1112479277041090568) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 8117261023746805940236) (lf 12953575601) (lf 12953575601)) (lf 1892579) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p37674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16be2d784969e7710942344f398b3e125a79bc4af0a053cd62118035086d08a617d822890173a540eb872e8fa7202c42287d29e673ccc62c815718013cce0a9815f19613cc637186349e5f16ec7844f2d8f4a0b5a794c3d71e5206e21c1c2fb07ba0e0a5ffcf2d02b2053c0ae8bfe9e5b3cb40af815717e13cb6608815318d53cae17d83829e530cd420b4f2781421272792c1551d52324275ac59d0a323ad2791c1771de93c860ff828e905f219441747a98f861ea278fc5a71db93c76254868490a7214c3364f1b805605ac05b80d49e3317ec3064f17802e08c23c0c8230f013c5676d8d2c9e27053c5fe4f118846113c7304f0f9dbe19340d5824d1d153c3675b87e89e171cb4766cecd0ca53c162398f049e13114424f4f0388d63c0a783c341082d3c1621184689e07111424b4f0189aa3bfe21180330875207e431881e8fff21943ff4efd840a0082395c7150e553bee38a85a10e4d3ace38a8eb29ceb146473a47898f861e2277cc1b307ae1caa77bc3ed039d3bd608a81ea9de70d7c20b4e2d884600a422684368feb38b43fa4ef1830a3b6a777c52308d13bb623880951c013bae29281449dd308141484e958b4e3a52773c36d05193b9638e85808ce719cc33e87069dc716ec22a849e9dc30aa476fc7150ca53b7638a872e9db700b40404ed9884e1a1276bc01b01991efe43787be9dab0d9c20b4ed38626034a768ce8b03e13b3e23685b109393b3615483e705ad3b2e00781469d9311ec0b9851f1d693b1e25785409d8b00b4761c1ff04593b0614d829918a11d5e3e187569d7f12bc06780f7009d3af628c847b1d7706142cd8eb49d731c443294787908a1e1a75bc86f10113ad626585509d6716842c04ea58a321c547524eb182ba14fa757c42308ee00bc2f984369d5b02dc7074eab86da0a42039c15900e53aa605b8ea78a4a050a752c5970b013a8e35d86b70b093a86230845d1d3f1aec35b857a9d3b06040f94e9b86f2051274cc0cf0766034a3bcc8450ef13a5e0ff82909d2b1c542c046f98052019a377c6ef0df21a1236dc37b0db53a4e0ff82309d230ad47084e8f899e033a6dbc6e31b6d3a3608a84cf016e00cc0674db7854a057c31a8db700e52036420880c9d171004209834a9d130bfc17e80208f4f205c3d34e878e2a15ea742c47d01013a0e142811700cd398601984731cc1369e11d8da69083205c4204583806a10e22bfc58308ca15fa740c029089a10e273fc6c50e171ac43854e7d8996155a73dc04f0eb31d6443687449cf3301c0aa8cce9cef0cd419981ba9ceb16742aa47e58fca116a739c7cf0fd139c6038848b1cdf1d5c3e187f09cdb01c443cc75100a21d2642e87488f771eec43c483d90de20f21b8c15b191104a6179812906e139ae19a8333036539a643d88789ccf144c0ce81309ccb396c0384e638eb61f3e43787ce9cc3131c21a4e5f8ee61d3272ec06f085a396e3ab87c30fad39663ee885d0eb921de3598da68f931f243e588769caf046403147b990f61ee272ac5bf0bb9394e0aa8b829ca317843424e359c6a0c22727c451092d393608f80629c97047c0f64e4989761a12183c6af06a20c1a723c1150199391625d85509c870f8c32847fb8d5e1a346da86bf0f761fea6e4c25f065e37243ca4df383460cbc6f9877e86130bc41844e4190ea1fd271fce3b02011eee43d885e8e7b1cf43dd836e9c7b38e41314799909e1e623e3c7c710c721944314e3b8e7e21a271cc799109e219a71bc35b0d5e0bc4347820f060f1afc1838e358f5621820dbc4cb01a906d60da8341036d38ce0e6874f1c6321bc3c247418e821f22717c8011063213c4184e2d90ea1daa428c76901fd1d0e3a188510cd91eae43a87aa8f5f1d0c3d7832e905721ec4154e2b81fe0cbc6e487689b97372c6da484d909e2132714c67f0695389e36886849c4b1944711c60106951dbe5c7815517c91cfe39f876e9c430bec35b86d70d090c7617c831c9c3f0464033436f85e60dba70ec45700cd386e415887b0ed13866108825e9c2f20ac43d87949c2b21ec3fd4e138b5a04540bd81f29c2307fc1454e0f8a3e050a706c6a10e0d382e1e183f587ea1f161978dc90f89382626a85509c0f06a4702c0b70285380e017807a9c0305dc6ffc02b00f537f620883ff069537ee23e8df9805a01f241fc83f0fa321743e84df788f600ac0c2807a9b6700bc6d94df5865e1e7c6f9c8650f6537c6017847700f91e963a7886f0f4937be1b482449bdb0ad4328473980e21d4439c87d1085d37ae3a98de9908a202a6f3c41b0bb210ba255c4ab0d09379610286849bc704440664de1883610bc10e8ddf8faa1e4e40b87929bbb14843424ddb86ea069c0a04dd98a4a11a2250c4a100e1375e04b87909bab09646e9c03b00a1374600b80111b9f0a0c0324dcd89be372e33687fd10ea214a3ecc86d0fb1372643d87ae9b8f01040434dc584fa01926e1c46f1b83120c24d4dbf8e9a36f643687589b77042c1a5477390da1dca6dcc77510de1d6a6dbc841102e1d523c8c47100f9128610c875110ba1e4224fc49f08ba1282410c823104136d625184de848b1ae4122834a84530f7c36b83828443088411480209b6711dc21b4db1847a0aba6d7c4e701d2140a6d6c5bf0bbd36ae1a682f1042a0e541834da9850209bc1a54da78b7e17f235ec6af0d79) (ReplayFast.packedGroup 6 0x94088881d1922231e0b18874903b06f457e8b01026a04cc0ce80b1102e20742c945f780da02944d489550daa058c795822907a61cba20fc0071a7635dc14e874d0ee636f43aa87a710ba35cc0de8aff15fa2c0458186dd078a3ec4154828d0bee058c05b8e0507020dfc2338527083e1f16012811103da033c06684130d523dbc77e86848bef0db46488229026606746ba84851e15135e2f385f70d090f16044808705aa0b5c01f803d078a0d4c3e283f08843067c3db441f9aee34ec14e806d03c302944bd40078eaa210442e8d731aee3a0c15a8e111a22001c0a58155192202dc702814108ca118429381e10c7216e421041e18b9e17646b180330876194c32884d70bfe3882003c0070b72105408a81ec800f35cc741841f056a384468884590ea637a43a687730eaa1e4c0b18c91118e161c0ef81e10a7e18942d382eb1aea094473380070431231e741841f056a384468884590ea637a43aa88411f66009446386390a82173c2ec84af1ac6113c21c4fb38e9a1f646de8bcb1f3e00e40ce8d75090a247632885fb088235aa395c6dd082a1caa463c09915fe2c0c36e84150e5a07c417587170217042c13646df8bf6182a210c6dd082a1cc220fc2bf0eaa21043ab81bd15fa2c0431986350d221b7c20a8fb10fca108420f88c7123a19b41e2874107e53ec62828507104635d27ccc0311f313ebe3c5887e9f3b0a8c7ce8d111796384401c82a9010e1d6c22d841d1ad53e7604c8aff16060a8c688802704ea04440f483fd1f393eb622780689f53009c7d44fab881e07b27d4c27500c13e9e33687bd06dd3e967028c909f030ff47c04f0182c6324276fc7150c993a562398f0090bb35dc42e8edf10ba3a546bb485d90ba3e8e3a68dbd031a02147d0c0411ad53e7e5e58ee58072021242ecd7710ba3b927cec09903d23e040304ee59d2a3b7e69d8ea5853a01c274ac0711d070a8c7488d1082270414089834a90bb1f0c6ba817b0e9a21747c84db58bca36be2ff85cc90bb1dcc6de885d033a02246d3c2a9051921ee01c808690eb02dc067485d86da21742898085000204da439c6011d15093e300824e90df09f4033486d833a399c432c001010921760c68125033a08a46ba827f8b3a1464242858084db09b413f834a90b70a8c14e8d111a76105413b82e505da0aa404c885980de2f2c42bc03910ab1d346de808690a70a8c14e8d111d2234ea427c6bb1b5d0c1e34783068e73106c39c48398b6a393a41bc0251d05209e2428ede9047121474a47cb890a3b92386c6b31b4d17f635985fc885b106c216442b883610aa217c41b085d137e35a84de8d831ad46da46af8d5e1b0235fc6af0d7d138635a84e08d631ac4386470f8d621c3a21ec41d0879110e20e844288831074220430d85e20c32185c2f1061510fe20e843e8f87121475247bd8f961ef23d0c7cb0f411dc63e587708f6721943d9478b90ca1e2a39dc7c30e751dee3e1877a8ec71f0c3b1469d90de1a7222dc86f08b5002e437800a8f1f21bc3c748039046200a3fcc8230ff107ee42781fa904b213c413481790ea214a3d8c8750f611d9643a87648e6b21d439a481190ea21ca3f1c87510491e7643a879c816721ec05947c1902e1f0239bc85d0e6d1f7642e87dc8f1b21b43c6473390da1cca3f0c86d10211a7642d869c8cdb216433647b590ae19b23d9c8550cd9186e41c861a8f6320dc30d445b8fc6116a3c6c7e108b50cbe3da832e8f171ecc19747678f620cba0fdc78d03f51d963c581fa81671d9405947358ece02ca005c73500151cee39d800a8e6f1cdc00547338e66002a7cdc029086d3a062118e809b570f3c73f45838846160a256c425095910d621184348d331a646d545cd884e1732219c423086510ee211843a8873108c21c4437884610da273c6bb09cd39862118e609b67108c6d94845895e154240ac84510293e661a58113062603327cbc7cf0e8d3e5613b82309f2716b47044f4b8a3a3d2a7c8cead19213e3e1c086849c1311cc7044f8d8b9600827c5c45d08ca15427c4c0f709f93e1e2f185ef0d093e162398423098e10ea7c1c423089639827b3c1111ecd3e062078f6e9eb3026422b8f589eff00c41184f7d808210743a3875b0fb6013c0288085010e10fc06e83cd1ef708e46e447398546176439c4f798daa0a3a7bbc7470eb6013c04280f7031a07aa7b7c0451edd3dd61fe82b905d53dce2e782511ee317ec307407f812611ec0bf807e9ecb02347b24f6f808e0d2a7b3cf67019d3db622b8bca9b93014402783591b913dae19787b310ca1e7c1574f69890a14642ce857c9ecf00540304e179c2e097a7b2c47b02fe008c03d4f63895e3d8a3a5c7c30e953d867b0848c9ec7136407b84fa9c1f05a47074f618fd23d7e3a7806e9ebb06746ba4f5b85520a2a7acc11f00d70a0c034c069001a01aa7abc2b505153d56371853e9ea71144280423784f60d2a117c237002208ba7a8c69f0e0d3d3e20b835f06ce03327a6c16b01993d2e28d86849e93115c0314f47831625427a2c28506953c4e7a281591e253d16607815318d11ede19787cb0f6d1dd643787749c6338c40ab815d18d138c6679814f1955202671888089bdf140c30a8def0c153d0e211846b08693d0679f8c0917ee054461d4f3f9e7e05340ad8c929e7f336c0aa8c629e7b1d1c3a7c86f0e9d)) (q (ReplayFast.packedGroup 6 0x412648e8f3aa08f04840f950458a4e1a12821c5bf047617f434b9041905a1f8c2ef4f3b88f218f438086f11e963cec342503f806208c400d80cea07b139c27e503b88f217a42f08f4b0aaa154481cc6f11c913eae6b58bcb1872112c6b1902d1f5640de69d9035852a3754819cf3d00e13eae08a8bcb007640c4042818d040e077c7ab801b0022033c06684d109e23eac18e50318eb61d743a7902f8f9e1d24801d00300e1391600385ad08f2077c57f8b031b8e0aa4146828b0c82190c36a85cb0bd21a147a58e44a05b34447fd902b979600ec003861d037a21ec3ad875d0f9e1d243ee842f085a013c6e9843f088216fc34b80dd06b2177c07f877110513e160ce808490a700d42fa8f8483bf001c42981df201b11f47f14fff811a01f2780c28305cd077e0ef8d6a87bf07fc13e8ffe83bf214c61c900d029601d408f874d0fb236f40208dc70552115c1ef81df1e0235d424286510bf6110c26c85009e0340340a58c3900ea1d346de80411e02021227dc4d909f50f7e806814b187201d43a68dbd1b8e0aa4429804108ae021408f8069050a0f7c7aec02500c50f7e57f8b03002e3dbc14883df06fe194c64884851eb93e6e23a85eb1f3540a66df8dc6a04f09b403050258dea1a12811ce671921408623c86fb0c79214e0bb8852a03f16e4398501d8e9a01d280dc0350bea10ea7e7cdbf00e9214e61c8fcf1ac635ac806814b00ea1d443e887490e9a1f646de842f179600ec57e8b011b8e3e7c4298dd3009e110411c83cd01be0d6480b870c9ca317a4728501988ba190280bc831065d40360bb900ca02b173c3204f979f2e10b2808c4bd099a1a12806cc3902963f3c6b1900d052a34ec15a90112027026420a82e8a0232f2c03787510e921f448018d6aa01b052c688900d00dd403e2868134a01b1d346de8e110552371c6b54f01833a3c026ddc5070a79047608e8dbaa0171d5c0375009887e401e21690058fb21f32801cdd3200308442174fff804e17b41184ffd8bda19027fdc2a91c213f461ed8f2a9f9f22140034fcb8052133c7e84f919ebe1f6a442c47510bb17ac320485380821074037874d1b7a1ccc04381f51eb51d862dc850283ab1b641c140079f2206340038c391aee217404981d3011a075469d8bcb1dca1d6c3c787cf110a358c3b08d110bb20a5c12c8fce8ec335dc7c8818d000e30e442e808d1796024c69d8ee50eb6214c7e588851ac6106c22d802d0ec13fe61a58fdd81d603bc01048859f2206340038c3910ba02345e580931a763b943ae87490072074c23b8fdc90bb001c61c885d11093fde01180789feb1f347f9cdbd01093fc66888ee51fdf17647f6c75b1fd71f3c2174fe18ef21d7c0424fcb8a1a141c64881a91ae9214e7c8818d000e30e46bb8d731eca11ec0bf8bcb00723f2c6b18edb1a2217646fb809303aa021469d875b10a609643c787cf1f9f087c2158301095e3f3a7eecedb1f8a34427c8cf9110ba3f842308e05192214340038c3900563fa469d8fdd083635dc03c808d17963fac3e7845b0ec2379c68847619fd61f3c01c81ff1c220aa404387610f4e10bc2e7861f0c4e08c412882d49fd700e43a3875b010e0aa47088fdf1a213fa60498fe79eae004403c4fe5802a018a7f1c08d1c013f860038c390056001c61c885d01013f7e6ea8d6a9f8f11dc7e34fdd800e30e46b1847710ba3f1a7edc3011c8d3f6621b84351faf12f435285e30d0937662428dd89fab133c21a4fd38552021a7e8c44d08693f3622780629f870a2c14681f506da1cdc3bb81349f23001c61c8d771ae63d9423d817f17961f0c6ba80391f86024c69d88531f9a358c76d8d110bb209647e88085033a3e427e8c75b0eba1e3c3e78749043e10ac0268301095e03dc7e7c02b01ad3f366b98fcb800e30e47e4c17f08f63f1e01780809f8b09640284fc3800e37dc61c4fc19f2e10ba7dfc02d00f13ef62dc81ee9f67201c29e4fa3882a380e13b82ec9b6b11dc7014885805601e242ec00702ee30e2429c297010200b468840079aee214c003807090b70ad417540079f4635dc42e8d73000e216c4428070923b08046da48859aee21746b9800715fe2c0c3a687531b7a1f646f4888508b218847d9814b02aa324470280b708ca119c293852902820dfc48e8bcb004a044406780cd095e1aa429d86850b0e08140f6802108263dba48ec03910f60aa448e4fb98b7214027d9c62108b214fc2a084af1f663ee45e54fbb856a194a7dcc587023e3ede22b85029f67012c01c887b1f3e0aa47d9891c9f6b136427c4fb388ca12146ba819d1e4a32427cec817105922166b5885d1ae61d3420e88849e4b058c702485b8c460a7469d885b02963c946ba85071f393ec632a857f1e1717ec741c4d9088522167d8878c903b141c3f2472b8b4e1caa003cd7710a6001c7d180708f8b07f401047bd8a1a04ca20fc4f103e5001e6bb8853000e01c21e2c7bd1109001e42e8d731aee1d543a687a71b7a001c69d829d083e052c0aa8c91016e38140a0846508ce1b64293837f0b7234ec0de8aff15fa2c0458183c505521f140368aff160602940f581130c02194231ac6350bef116429f441f8b72001c69d8d77053a1d4c6f4874d0ee636f43aa87a7108221746b981bd15fa2c0420f86390c6a116430b86190a7e15042578697078a0aa4146836d0bee) (q (ReplayFast.packedGroup 6 0x1ff46ba8fa10be91ff66b580411d7635cc286855b000e33640c7841b15fa2c0404290930eb61d7405780b10eea1f3c22d87dd02661b3c39ec42d085e10fc22084b30b7e3732336c45700d113860ef802b217642dc6b18bcb000e336401c8dcb1aea065c2fa875b0eba1d243ee875f0f0e144c3ba81331cce02b405780b10cda205420d845b0d9e42fc6b9858b0ada073c27083c10e7a1ff285fc1df217b00ac0c280808cdb001c66c8441009e014411d80f701f61f3c20d81df0056001c66c8afd1602116c216842f0d9e17142578697019e19b40c287b71ae60f042c581ce9b97077c0158dcb2177324485cc16b0101372e85b8d631796372c6b54ebb9d76077a6e5c00719b2063c2ad80390836077c57e8b011dca1d6c3ae87750f9e1d243ee804f087e110407c8ebb1ae61434849845b085a04cc05886cf0b8a12cc6e54ebb8a323aea85bc1df00563f562258fd4a16b11ec0b9807aa1670d4435f50b1895e10b2857c3dd028d42b60cb858b210942ae6dd85f521531d8c40750a7831e3b92852c02f08ee428e047807ca14300bc23b84c7089610d27a2c5cf09411c061388f448247048c3804fb38a1a422c2c587731f65417682e8074a13f12bc6ddc58b1b7542760b780b7028d426e7af874690e31d0c43886e4a13317ec30942238446008284bc5f30b05422e0c8851302613d6e2d5854e9da7046c76947b58e1a110228bc37f0291145628a8517096a1fe43da47f7894616fc25a85df104a1fda70bc23b1c2e1c3261cc4a309be12d472087fc90b311d47e541df9ad630e40ef8d7310b2115c0038cd902b601bc3a68dbd1b8e046442c8007004a422c00b8f5aa117018c845806690b321646b550958f6e201426f86c10a1214f2849c50d031e3f84098508b8506029a7c7c1171edd098e3d7879504c521660038cd91872077c6b9907f192201040ad806f0e9a36f42fa8d750a4a02140ca8193031a371c3a887490fb2216420e8afd16022f2c05180b702923e3c6b1908b212312bc72e4f8f816e35d42928aff160600cc26784390bc617bc7b68f8ea11f046c846c1090695422e21f8441009e422c4c748599872001c66c81df1ae6056c020841d000e336457e8b010896358c72e806f0e9a1d4422b8dbd0fb21d245e58859010a17d421f8441009e064c0ca908b8d8208f4844c0fb0f6e2012843c18d010942162fa9083839a42063c3875e886717ac2195079823221d20efc1df1ad5387e0128e1e9e7705bc43a4701820e0d2a2fac1970109077e61c81df0bea358c79d8700a09f02dc7d2c0251f3f132c08c80ce8e0301047cf800719b241fc648851f08f22bfc581842f085a173c25785570aa21c043788fa50eba1f7421f844109b217ec05b84ad20f13e960038cd9010a065c2cb8d749f3f3e7c3e64f3b800e336483f8c9100822bfc581814b00de1d343a88dbd0fa202140cb8d751f4a11e42428dd9084e3cea7d2c5970a3e11e42e785e90bc210ac257854f0de21a1405e8f6d89c612b22fac5f5209e077e2fa8c391aee39846b181df0eb61d3c3e78fa483bf077c0208f6ca0ff01040c7814d20fb021483dcdbf00dd41de7b884428beb30e42fa8d7708f2001c66c8aff160635ac02090770896358c7b6875b0eba1d3c3e787dd00de10b4217843f0882053425785cf09b217ec648851f016e155c25687010de241e62e68684a0ef35ac0efc0411872001c66c814b00de1d346de81df010917d62fa8d6aa0eb00e4027504da0ba01ba2fac0410bea3db43ad874f0f9e112c6b18fa58e7210bc0388d110b9e0a740188d3b03fe3e527cfcdbd1edb001c66c904d010a06340c78fa48beb3db40a5800719b2012c037874d1b7a3e7c0efc18f02de3242003c00703be17d4839c47d20e300ac0404f9b88fa3b6a2fac5f5023e3e6a834c29500e13e6e61c85f520d201ac69d8f9b04fa344414a80710e9a1dcc14281df004a41c46b99059003602b405b8c910a1a055409a836d1ad636f46e382a9052141c62fa8c3920d201ac69d8f9b04fa344414a80710e9a36f43aa8793050a0944265800708f234440ef80d106020c7410b8701000641342ab45cd840a1732837c5ad20db1bec2aa4f9b8bea41a40358d3b1872001c7cd8d6303be41b4688829500e21d443e8802500ce005406784af0856173c30a506d804e17b478b8066a0d7416c6e3406b813201aa834c4570be9419e158828aa0cb06740445063819a1aa406750618996034282fc07120bb396c217505b8eb61d3c0385059819a033c82bc6a90639415637d8642a0a71104828c2a9209317ec32850378bda41227d5c5cf085d214e22d88128beb3eac61c88530bea35aa816c5290702051a747c0331d1d17d65e585f51a2240dc6b985f51a22001c8168d63179640c46e382a903be414c22e846120a1414e32085cf085e10543eb82e50e9609446e9502d88ea17ac01984368beb001c10385f5205a358a828cbcb0072371c04282a9031a194470285fb192211040aa8f908beb11d42fa504d8a32147c6ba8f85192140ce00d82309c8b3fec04345f58bea3cd2429cc391f562f2c6b58e451a76214c81a8d10a05740cc6e948539ad6001c1038ffb10a640ac6b14e45800e35ac8268d11179641446b190311c894146003904f88f217ac2638432a09b17b413b8614a097110406bce591b8d034606b800f01a1) (ReplayFast.packedGroup 6 0x36228c2c29d052e0a6c60c50b38d1e42ca8c1c8631095460622b8500a2ff3994216517d88ca45ee35c86b70c9945e60208039177945de01c8050a2eb11840408011051d45ae0a98074a2cb00e488b516183da45842a2851f0a3a103489184010826119439386510d6e45ac8b2828ea2e700c40665171816a03328b7c0b520b145b67318dc6a2d71c9c35b851f0a3a1034891851b0a32139c19e8f4b040a0a3a8b3c7dd0885458635c81ed081a147c28e91230a8a45848b351699b7a371a6dccdb91ccd459e1488ee905fa3d2a8b0c6490e4d15160f684650a8a1bdc390864d22c213f28b2c4670036005c00880f5048d430e01880d1019e0be486151639ede019a8b0c6b90a361464273833d0bfe3d2a8afc483092d457632b848ea2b718843c6515980723fce7f9874ca2af059c89b5155831a15f28a9c86502614546011808d00c5453e6f5853ca29b141c22d514b8ea21d3c3e887e9085a122c25785870aa5452602084408ab33dec03845538aa611842ac514781de039403150a38046428a8a2c041087d450e3e98540a28316e420681f2a27f187c217477b8ef6203a813c111004a0ff4204840f20b23dbc05a9026a27b39bc2474f7b807221ec0428051009e0f3406d82c11ef544ee08b913986220332813c099204d44de230912ea26b00ec21f51339ce610b2898c15500dd44be05b912d86f2051a851c47d21451a2e34586bc848f0084744824706951b4e3698468a2570f3c3855129801a005c11a512788f605fc2a851258d1e1afa891c3d31e5544863498355072e0c2288fc68d01fe38ec35f47c78d461b54795833307b6384418e438382720e0a1f8c3570d7e1f1c1f8511d8b7213f288dc7eb0919446632b848ca22f12348698086a22b11bc24b50c7833a144c86380849c2f1d443a787d11bce385c217479784be0a9c3ce8796a22740c443d51118a3244427cac03503fe17cc7ca5111890a11a2887c2a300e14416245825301ba4412886c7e70919442e688848ca21307fc28f851d1c220a3c1598f2a9ac716ac6b151078dba190a882c5892207196442587ff905e1ffc880c5fd0cd2137a70bc03b0e8e1f6c027805108820d6470b50ff8e923732285c03b0a0e142a857d0af1c0943f601d841b0e8e1f6c3f4804f087e122c07c858d039601bc72e875118721f4434b842ea1ef16b487b50fb82d243e628f8550a1ef105437d8730a10f421c0f650f58d7e1f1c1f750f38b363a1a878c52521df05ac70250ed815a034a875d0e721d339bc6bb50e782b601ba872cd7309153a1e2428e86a1c73fcc3a24e0782c6381a870c5f31d29437e2f58e94a1bb1cdc3a850db9fe61f9a86cc58f21af063c86acff50915434e3b187f0a1a312142d08715031a1602838c78d0fcd3fd63f38dbd1dc93fc60c780849aef163c2454d738e961fc26b5c00b0e6a1d9a6b1c6fb0a9d34463ee87ea99b339bc0384c918a1a116a5e5d0630d0921f66de87a28ffb36f47d04007800e35aa3e2c01500cd077e29281b8800f077c02080071a221ff443e8d6320e211f46bb8ff51bcd13863e78de680ab11dc7e5400783be3fc45e5802309c2052c0038cd91f363b6c7df81ff1aee117c23d84771c220a3c6b98d6305520f6c0a88dc719221d6c05b87cf0042011402a87c4a19f12fc3424ff189c2052c0038cd903be41c423d8d7308c205446488e05031a02dc015847d1aee11dc6b1845f00963fc40ff8e110042092c0778048a19b1d6c865c7cf085943263e68dcca0e313840a5907103bd431e3b187e4a18b3fb47724e0989ee3822861c0b50695430621787d50fae1e4c3a58219217f000c0284f4982323d2285dc6d51e5542e62f5844b1b6542de23e807c9bbf377c10c502384a20b9a6e5c74b00a135d63a387cf1a7740542174b038b4213f257fcdd50bb23f0243ec1df0e7b00ac23b8fd489c3077c015800719b2138423d8d731a76372c3ad87751d6e1cf443e8d751b7612bc08c80cf015a02dc811487d8e7a372c3ad87cf1a76077c270847d1aee11dc6b1846108be21f464880b71c0a051c1ee81af02321f160ef802b15fe2c0c06780cd095e2c0468883131ede1f141a54b018bb210aa43ec73d1b961d6c75b87cf0eea34ec3fe81df09c211dc6b1841b08fa35dc23d8d730056143409880ad0232033c25785410856189422d473d9b961d7c40a875d0fba1d6c75b87750ffa077c27084771ac6106c23e8d7708f635cc0038cd915fa2c040b58c910a1a04c40998001015e02c439e8d750b1636ec2b7845b09660f2c3668617102e21f4385473d8f9e077c23b8d63083611f46bb847b1ae62bf4580855b1ad6116c30c873c9fbf07fc82c4fa1808202126e5cfa10ffa021269dc1df09c211dc6b1802b179600e46e5875b0eba1f3c3a48d3b19223afe0b58ebb816e373675f842c8a17142c284843f009e037439e4d3b9b961d6c3ba87fd03be138423d8d730a1a04cc1b6875d0e922f2c1468f21056a34447ef8d3a9b972f2c77287fd800e33640c78dcb1921138685b8d6309c21ff464881df005642e26e5c1df02d6001c66c818d032e38142928d748ffb012c20d800719b2063c3fe8d750a2637346b9858b1b961d6c3af877508b61e1c7338133039a073c05786cf07820d5408087690f720dba6e6c7fd1aea077c01581851b961d6c3ba8e67015a3e7a6e5c00719b2)))) (q (q (ReplayFast.packedGroup 6 0x44446352cf85ee0bcc80752cd883643760208e4385ee0bd486e806e83cb390c326406b88aa01ac14181e5093d4b2e3e6842ea49302dc92452c98b3a1542963d24506f2190c320902d0a4e0a3c34f8de4a43700c490d52c585ea0bc410e501b899e406a422c42d108a01ba961c41b1cb94b0637d817b0aa54afe20d82f705ea00e424692bd8e761fc295dc16f1d590e8617982f102b20fb41d04ddb8076013a136c1671bb5042e136806302160192136c047008a04741368068a57306a4292816702854ade1b9828c9c9b009472645178a4a145a95ac12300cd21f608c887ca56748f4737925690eb12bc43a52b18c3e1e32957c01f05154ab61b7856ea5571f343eb8dbd0e963dea954c0391eed02fe05f8020a54f162424552a5895e45fa951c0390be94a86283853e9db3109476c50bd88f642f2757c44b1d5d4a7e12c922aa53b3fec6e3529ba0a61d1279ac4471e694a6615490229e6b17cc79a5297883a141c3c64e078a4a381a94ac5fb23f94a4e2838540a52314f48e4cde92391406e23a901a9feb3fd46bb528f8f9a1f5c3e88dbd0e9643e63f5808700a20b1c24641d588f643e209fc13f03a9377e6ef842ea51b1634245528b805e131c8f14819832e162c2838818a51302dc0a45085888a39826e5cdcb0fad1b362db849e8933065c84243c58122115424c436f87961b341b783c50e154a1e05b8140a50b13942be464b8c9611a27a0cbff1e814a0e2b18324a50308f443b527f86b61afa93ec35d237149ee1ad86aea4f303c40dd527781ba03fa93ac84d0cb143d61a9868f21e949ce34486bea4e308e412f46958d2a0c22937c35f24db1a8c18e41e583ca0bb2387c6c50e1d49ae8ac806ea4d3434c8324e5ba21e396c58043f18d120fc290ac50d242a397c03a52678dfe1552932c6cd0e1d426e01c909b00a1498e15482e4a4c3173c826525f85520baa92ec6fd0c85496e3a4804ca4b31c14321489f913e00823c8c0910f21395e0128e568f4b0b643d28074903320642b6487d804a1f147cf42d7811221f416b525782b601d292ac183019d41ee0c7814d20f60222929c027061e09e411652519ad20a64624524f8532057c03a524d88ae2f6a896c51f2259492e26585028e071c0c3424e9b8a3e05d474d524986f20502923c0af01b604c2922c16d225d0efe37f83bea4870c3c13d822ca48336f488642d590fa0b5291fc685084e444291ec58f091d48ee3768684a4730d14143449988e212628eec36d1e413c36786853ea0e321ec11c8039010a013c06d83cd23b912268388488a46f00f40c98084a46b04640345233831a0f9c0e74f17801a3c5a918c0271d25206640c8763010948be144801b028d48b601c848d1ae60142915c48d1ae6374a914c50d031e04ca3c8c0230f21489e0a4801b051148960bc81f29d3b102474e5223834e07a2910c0bb034a050a90fc17d00f148760ae8ef6a4370c5411652198a4a3ace2428eb2877f05e420683bea42f09a40fe822ca42b05540984deb9bd601d2909c589091d48462308640a41f00a421c46b187a21ac2906c19721c5482e0ca8ee4a4130de4146449b88de126a79ac46b1e69481e2f6920588fa1902829c0411b7a1f648298086862f0c5c34244998b3e1262901c50d02a204c2900c15d0b16141c7aa4f9d8b7e18647ce8876a2ab1f646de8041228a021426c91548b5f11b42d751ff83fe0de414751fd80761102422c14b108947ee21687d30a7547e62cf8f08a3ef16d424f51f58bda18fa8f9c5b50a05402e29f900b101d47c607b81f2a3df02f42564f3988de3ce28f6ce5f00dd47ae37e863ea29f453c03a51e98a32358e23c8d6289730b240e7432581c21b02081c5330d2612e207ec103064a03f28f3c01b017647968c581b8a3c711dc21a50f982e643e28f0c86d0e993e4e28c8f929f1313647c451df80721d343a88dbd0e92021c0428051009e036c1e6823923bb0d6471551db82a621b221dc02f0875476601c90e5a1ca013a8ebc45323ab046428151d3909e13e28e8c01b0022034a8e7c1ff0469449618587ab2249473625184b4a24b218489251cb841e34828e4c7ed0915471e16f828aa38b08446624e7b807239ec77251c3829a01ba8e0c21104260e9a24cc4810931387606980151c3946fe0ce8ee4a37b0a7c03a51bb830e03428dcc68d0d7d062623d81890101438e01c90e300a106de17c82ff036d46de77e8c32a36b1bdc39851b38ac630e28d8c2290ca546be07281ba8f433f0402740e78f4220d2071c0e701c600828d6cf6f0041032e08a80caa35700e473d8086a3530aec15e834aa34f06048d2c6ff0aa5468e2f185ff0b9921b63b98dbd10d946863a7919f8fd2123288fc34f01b6447a1c1c383224607c28cec5e11e95466e0768020819705ec06551998996154a8cbc5ff0ca1465623286b90d6e19528c9c2a5054633fa77ec5451a820a7c685454585320a5468b40ef85263092065c0cb0a8a147c28c80ef03aa0a3c14682fd040a0af40dd8349231d03be28f851908ce103437f83bf077a154c17c86a907ba06ec1a480ef01d63bf47a540cb8a3e1514008828f03aa103437f80cb077d464637f8730a31f3d2c37b84c90aa5032e0658552a31b00e4041518b87c20f74148518989923d2a705c2c50472382a8b0c025005602922a2c5450aa613248b05187833a) (ReplayFast.packedGroup 6 0x9c13c92dea5e7006c11651bb862a46ea798c14f1ded3aae14d8f30826f3aac09b52ed8a1a4bb2978c0b525df02e42734ef188f63bc2976c1510a79093e101824ea5d709c43008612846f09ac11b52e981760522973c4af01ee13fa8bac8410c6d3b2e1bc8171226e45d47658080a5cb02dc0b580cea5c702dc0b69172828b147c0a251898b564622944c52525114b862d581d4a5bf0c4c11652dd82ea154a96dc3d7082d20260ae858b2402202477b51898aaa46242a9509d82b2073a115c51f2139088e1158222a067003c8194f3f85f20bf411a4bff80da2ffc79f52d982b2057c67952d78a1a055429f52d588c2190a207c50d0a0e2e4a140c40f05020bb2969c7050c7d336666c848ca59b056c6dd52c588ba190a95cc0f704a2014a937c50d0a0e32b2932c2ff05f6051a914ccc102aa317a911c3e7242f16e40f652158b6a125a8f3c51f2489478e05b816d00620c5406a51b38a5241127e8c28f1fa20a2a8d3c4af1ac5464e2c6848ea2d7006c0a0513b80620c548e7513982da3ce689b8f38a1eb44f403750dd8026007c11650938d4e0c72832c4bb0aad415635d80f106953f6635c860c9fab1ccc3a24fb38c0a0b927cfd2970fcd3db62178f499ce64a9a79cc0b702da4b1a117c315045d287e04c8a1e821702640854e0b86a6382a780c44b1fb13b7e0a890929d6b0b4487a4ead82aa48526e7d1e703692d060a88fb2960b121476f437588aa0dd2035c09b00d52be60a89228958f0a948b54aa9853a464a3b2c0252275151614e8544819716cc06540b385ee02ca0fdc2f503f51cd617a8764860f0bdc39a42f185e20c1a54ec027242d298e1e592649433120479c47c78b66469a3cbc0331fa91dde1d787c6887714847b64329876a49ba193c02f23c50c7e23b843a825f04bc4de8777025e0afc4de8329025e0e1430e82ef08360bdc17a8a1900721ccc3a687450f9a01c459d831f064e400c3cb8050865304bc4de83290eef0bbc5748b3b05de106c17b82f500821ccc531874d055241a43bb4a9994d61232194c12f137a0bbc1948b3a94e30264536c40905d90ca609782ef0836010453182a924123c04538809920fe2a72097ca6d08f23ff409741358b9e4082097c12f14da11e41948135153201c43aa879315322adc80a92c495330a6414f8aa8825f04bc536c329026a0bbc20d82f705ea2ba414c80710e9a1ccc0208b3a94d739cc2174a6385ee0bd439b8a018eba021a097c135025e106c17b82f500821ccc39b8e430e9a1d740a580711b8e021414f82a9031a3ab47088a6293db11e482a49e588ae1852194c32913da11e409a86411ffa173c55b829f13ca01c24f6c2ef16750ca620d82f705ea010439987cd06521de623c8d3a86530ca420d82f705ea010439b875d0e661f343a2874d05de2d343318a1910f6400c15487779c222b1a331c46f0506027422a82ed093e1c9432143a382de413a179c0e5037104d61778b0508f219042e78af908360bdc17a80410e664b2a097c2ef08360bdc17982f5025e052c0a98b05026a2c240ce8513026e1ddc3bc87370ebe00e4500802520ca0aa4145801b1f3d04d6177812f02a62c1423c814b1d6a198a097c2f705e601bc3a68773026a1414097818d10da1d543e0841b1c8600e4020866305de0bc457c8b3b14122d0423c859d022205ec0f6855507ce1b741d1466385ee0bcc33189ed031e01bc72f812e93db106c86e8a928cc705340a98a8486530bd420d82f70082002c3ed87370eba1ccc3f387cd05de0ca43318fa1085a122c8d9843e93cb1d543c992c4937b11e492c47b184fa01a22b6c5070ad909b605b826d0812058c1bc9287051e0eec14681a5002e004418882468cd706349244667895e4b421d0c0251e910bbe4f6866b0cce1154536848308361ec4721806f006e1d543a987c11bd229ac54c8025106e2a4c4de82ef15f20e8456e8375813a373a177c9e502da0dd417749bd84e2387a1bac0b7004a041c89c80cf01ea12bc0d789bc85df05b41778375069617fc0f25139816e03a407880cf1c0a12bc29289bd9b762d021bac0b7004a0bbc17982f122760d2c1ba8147137a14a429383190d091ec60a5815f02b60bbc4f28a6b15f22a4c54c8025016e09b489d8f6e8ccf106c17b82f50ccd19ae20d82f705ea44e4333c0410e66390c3a6807105ea106c17b800b0fb61ccc3e6873b0cce0c9c335842d085e110429885fd0fca20b431387b0a27329b44f6841b08a229ac50480391c86052c0af815b15f22a4c2db913722bd432608d913887430a641d05079856a0ba257ec74521912a6604d8e4c94db05548988e5f259d287e0128e4d0222058c0858f81244527b64f68a1f02b6057c0aa814b08360bdc17a8a6d153210b4257853509161fa4005804114d6009483c4a9985ee0bd43e687d10e661fac02092a714d602dc57c8a9325722d02536c9ed143e056c0af815502962a645368afd0222009405b92d1019a12bc18a917f157e0a545718b33856a482250fc1550296106c17b82f5143e1ccc3a687450f9a1f9c038842d085e14d42458a6d142202dc6e680510062084455f4a1f808200e450449ed88362ccc721806f00721d343a78a110ee61fa49538d77259e287c4f98e0713d92cce96692d321ce1d3c3f48d7716654b4e20d8e5d00de12bc3a68773259e29ac54992d1804a)) (q (ReplayFast.packedGroup 6 0x1f94297874d1b7a27cc4fa8b9f17463e84021818d0f862e92865c587172e16345da848510af45545d748218e7215349f782a5172e2eac5998baf20fe2e123cdc2bf08361ce401c88572196417c79e807122fe33647388e6d06b21d343ab861f0472097c6de87e50f36021429788210abe07142c850cb856a01b42a680a327de0a9439c854d21960b9c20582511972426c87193f10382122a9f8c7e90fce1fac3a78dbd0e9201bc77281bf20e94fbe13b82e695730a94701840b000d215e55c885700e14fb60af815319554f4e0b193d2907f176441f46118bf218429f5c0170022018a9f4cf5917554f9e1d7828ea46309dc97e4fa984ea48c27c0cf811f514ef60bd919885c700e483a805101ee09440f493bd05c54f9635b864ea7c7141c29d426da48a119c13653e18fce1fac6de87491ef54f7e00d93dd802203529edc7470eb63dea9ecc58709154f5e17c82fb07754f5622c853aa69f04540bd84cb269e46629e9c0b71f314f4628c9154a62f176498b8de68aff13940d5857ea79f02dc9b5485b804a04441418061002a29c40bd80cd20b20d7c42d53cd885e4f2e2e78e92a79316c4767817b1f153cf60388f3d20e94f1e25788c6a75b173c82f4eeb8d6e1cba4fec1a902ce0de477546cd83e603940f7454d9eb23a442a689fd278e4eb404f86cca78f1ce42288bb093fb3a442a68739082a4f1c5d985b3236a27f41528bab056a3d5c14686ff0f8e081439684c31c4127f639c93c7176616cc4fe53c78e72106c2dc8edd176a141c95385890fd239c43e7845b278b189c21753c38f9e42c43e349fd99b21ce44fc89fd175e010c76e8bb4a7830ad417253bfa3660522899d13309194ac60ff8f7ea10f172434f86148a9b153478484151d221ce484382a52196001c69582b505ca2ccc1288c7902aa426a843c7390072106c038905f22fe1d343a8874f0fb21d243f4804f01ee421c257911d09b2451469150879b7a122c84380850b0e157c2978edd1a61421e958848c8a9b153415285b31e12105484390cb80722ae415482e504a248b4028862d1f81421e8c88006957300e488b887b0c5a3fb2323c4af2195172630a86130b9217e22a6c0710ea21d243a687d91b7a16cc20a91b50e72417c2e78039009e014407b82511fb23a4430687310e5e17ec2ff86ed0c8e452455c8ed91e9611a42a69086a77b0634154918ca77706340f653b985ba194292fc25124bd3c262dd809f1e114ede154818d01054ed6231845f0939046e08d93b389a2140a724c4c91c914b8e18a92e2a7630fec9d7c7190e5d12962da84a4a75b1ce45d852a18b164a8296ec6ff25b94eae0c38552a753054c0a68cdea34b061c8d245158a1a14529d3c4571b894e962dc872e828b05a40a253a3881a059c0f651998b5a46629d0c1150b5a05ec2a981ed065203429b5c11509964daa8f6c5cf0c153b4e0188ed2a11705348f6908aa73f109c1008020a73b16842729180a7372b045628700a117053484553998d3e17e29cbc4a909cd4ae608c91baa4970464925504384a24be2252c50325721852021c41b20be01c48bf8e710baa174430f874d0f1a1f6425285110aba205c21f843d105a010c2fe502f8fd21fac8179042a72b06042a95393852a34a29c8c11303d94e3e1af834aa71b17ec326538b84fa18529c4c2fb05fa0a426e2c0271b893a8e8be8ea2a70f00b490f5385895e2c029c1c31101a14dce0b481ec846f08dc9b9538182ee03329bfc4d10636034a9bec6490c1920364068638a6f71f346f353799c3617f2768c5b91da14dde0bb81f2a6eb05dc0674313862603429b9c31306d54dc614d86e30c714dbe3f492a6a6db1c0408e8068a6d705ec067536982f20c5406853678e1a386e70d80fea6cb20149b1c77101fd4cb601d932ca6c317ec582535f89ca3a2a996d32d00a14d760898502a6b71364998532da26a11046ed80dd26594d66257935789b244729aac51f24414d4e0bc8405062207cc27880d0a6a309c422b90550a014d3e93680d0a69b3b2c643483f885e20fc31b534b816a00829a4c18d25754d1e07b80d0a68b4c8c217534388361f64285878ca68317fc326533f83064cf618a921b003645ca85fcde70bb20a5c12c87d71bbe1d2c85f533b9006137a029c315030600b406880d501ee006c029825124354ce6003933784a24bf221dc4bf087546ee26591baa66b0aa43274f1980a2173c78c533384a21832821c03b0fd21f9c3f587cf0fb21d24216842f23fa410c02853318b5613f221dc0b908754c862e79320a65f47f478cc2511e314cb63608e2f0e194cae34b9326a653138c743532784aa4102988c02d2621276e17889daa64b16245d2523f8dda1bdc91f53238b9e4c7a990c251263f00b4749463585361b8c0ae8634a63b035400d8234a08316fc82085fca237195c88d531b902e20b438653198296373209bc01b015a04da97fc11725fd21be013845710dd4c5e3ea88410c7102ee05d8020a62b0bfc17c80d2a627163c6ad530d8e2a4c32988c18300f14c3e71c86aea61b1684397530b804a041c05a80cea613136422b9307823213fa982c4d909fd4c0e18a80b522e509e613c826906954c060b68146a5ff0c4c8b952b588ae4ad297ec1ff24354bee13e92f988ae387a97bc107016a03d20c8c1911e61446e6f387d122354bd6257842aa5bf) (q (ReplayFast.packedGroup 6 0x1d2c3e68dbd00860b8c5d383bf807245dc94c808685c710bc3e887eb0fae1d2c3e68dbd008605e420482e317d21b341df904c854f10bc03680a3209a253c10dc9bd043509b65d88ac327b5086e217904d08121f5c3a5821b04da4f0412891770edd09b620481790fae1d2c3e68dbd04da492450b818d2879086e0bc840927ae10bc3e887eb0f9a36f43ea879309160a9c3ce82e50516094400d81f500223f6c10d479d8b0e0aa415882b3011206340f68eeb02250a9e3e887eb091a010c15f82a70f3a212432c494f8fa21fac3eb874b0f9e1f340218a73129e0efc5af8da104da055465743bf8fa21fac245858702f210249eb87d70e961f346de8043077e0b94904825122ee2fb40aa8b94929f36f4021841b0d9a2fa401c917723ce02141048caf024e1cca366c48b0b0e10248c843bf85520ac4159887b0112288c0c6939082c3173c0b083bf23d6010c3be806f0e9e1fa4539848b0422161c84d8ba7144628840bc84090d9a253c17482b31b510efe0b083be959f122c0c690da877f19ac1df4a759ca62e8a335c5cf23d50efe0a5804308360efc106821114ea2e9c1de90e30cd631ba53ac3bf042208342048043083629d4a1a8acf14462b4e1368b94959f052c871818d1f7929d62048e12877f010c662840920f105862e78043083601b4051816120320efc0378e5d0e9a1d3c6de87d90fd21df4245928314e6084484d8be294e72b4c56793db176d1df66978be90422426a1dfc5cf20321df4108820d08ca1174021841b28660efca1a8cb3172a32bc53a8a73090a477c6548cb5205e4a9a1dfc40900860efa059c41b007202cc02887470f9e002c253842c877f05e41df8be92862122c2c39266a8631fa43a787cf0b6621121dfc17921c606341df87c70b66031c0f6477d8b9e010ca198c7f0efa0554699416182c2106c72e84af00da028c20481790b9e50cca18806f0e9a010ca1d82112136414c5f15431a86218faa1ec039231a014415493c384a20b92144cdbd10f50586144806d014610242e7943323d6010c20d943b041a0844a1a816117291df60218ad3159e2edc9e193da8513173c969806d014605e420493d70086106ca19943b041a08440b08a23056a3d5c5f1828d0406081482983730f9a044c21684af0511058601c83bd00a21d148298ca8816700e402887470016438c1de80df02c202cc3be543b976e4f046949439a0a609449eec7451ba51dde01c87771f2f01442578f968eef3f5407b841b007241d48d587470552002c146828b015a1ddc9ee543797662b2c9ed543582aa0ef45f6543384da482435c82dd0c1950c608a8fd581a21ddc147801b28610ef601c90e300a2049c7ea428981a20c649eb8289077a0dec342943305150a2606883190de60ebc3428289286702e4a18c011019d50be0cb8fa0a85b00947c7c0651f1e01a2a15d4191bfa0bb299ac5fb26694a0e8a491451f42371c11e88771c5e4a0aa14c34b056e0baca13c3d90ca548d622b9234a84b00dc97d53cba796417a021ce9100854f363e793cca84310bc21685cf095e40fa4ccd1491a45010e4cc905f0b9e5084021540b890a414a70ec1191c390ade15b940aa33f3d5c15a824f051a474417283d3271d385e2c3845723a926662a68e17054a010c141861d0852467c003809d08aa26628cfc2a3054a32e48cf814b029a056c639904f1a25508e82f85cf28430a0c4f2541f82da3812a0ec40b2619506e00b92f8a8330be417e822c9c07102c7015417a57606347d0541588a648d2a09c6b90c2526668438998a823027422a8283246926664ca862f1331503e2059190a81b0aa4044540b85720d2aa04c3ad0519467e037904d0e9e18b48cf5407856a0b9aa02cdc7225b0aa43cd4e1780862ae6141840b278127860ba912c937f05640ad8bcc80873a444f089bf1c2e010c55c80750e9a1d443e88de70906414c5d74ab99c2e15340ac8739280a2eaa4f0ce17157126fe70b80430a9a0a8c1528bab280a41343168631056a11444df89e107620a32a02cb97029a056c5c291e71765020e01c9075037e020aa01cda90c29500622891f6a7ff037461c538f85f24e3a70bc0431c2e4fe29fec2b505214fe603887510e9245fc257905f0b9e129622884a49c2f3a4470b5319845e0c5490d85cf003610bc8b987d701ee1d2c83a4e1780860a9439c82bf00724fe42418f571a1e006c0088e1720a601bc3a287cd26314fe615f93f90e724ff4037874d1c2e36f48538b3318ed4ff60a5814d166600e42418f5718ee006c008905315f94fee2288614a7f33a4401c854d0e7229ec53b82bf09063d5c65e801b0022385c9ed905300de1f3c3a29318a7ef168474353f58e2a3eea9f9c0710e9e1fa43a68dbd1e7a4fbe77290cb838a122a811c7e50fd13eae1be86849573153439c8b9693eb3a445cb49f39d2232f2410c27725611e6e20582e48087010c3cd854d00da028c15a873927de2ec23cdc04300da153405182b50f3600e403887510e92408c028479b95721e6a3f2c7cf1f551e6e15280070e72153465f8d231666141683f8c7880870ad4036854d0146106c3cd87391042417c8bf807119b239c42e7874d0eae187c2c387d90fca141429790cb04ee0bac021858d08220ffc30685fb2292282c5ef8be10c023a1c82a87c2808739c48bf841b20be336430f80710eae) (ReplayFast.packedGroup 6 0xb9c17683d528590ef60b180cc875f041c0598043075e09441de8b9b19be12ae01c846f093b35d402843af820e02cc02183bd1736337c23783af029607021d7c0b3020e3a440218cdf08de00e45438a8b083632e432086430b9e17842f4842f209a1f343eb8dbd0e9645dc83a820901ee1ccc056887b075e02141548c63031a0b94145902d1c0a0ca425591d0877b3c24059410781665044059810708de4972083c043020e052c0bc8ba72136413412885cf042208bc66241078086041c3be825121363c245d34107877a010c0838a65016e49149048379226e40b4232852705ba0b6c14783bb093a4f5c10283190d0a16ec5534a6580863c244dbccfb02aa31ba083c3bd0086041c67d8aa3154e05546379245129f48241bc80b70a4e14a429282b3250e0a3c0dc80110b6308140728bca877b010c1de877d04a2426c5d391e70b611df60218107174e4c6484d91c520990ef6021877d04ee479c2d88ba7077a33122d8c09f081216c476782e903de3a7424082b3235d1df60218107174e4c6466291e7077b31bc1d7c03908360ebc21787cd0fae36f43a5808522ee049c104873a875f084410683bc856311bc0e0d2610c81041e04f8a6c816702cc3be80430836041c00390eb056207040a58e5d209a01bc34b85cf0e9a1d3c31f8dbd0fb21fa491b928d1872451437d8d6c838343ac1d781c100de1d443e8876f192641fc6b641c1a1d606f45ff876f0f9a1f446de87eb091607047d08d6c8edf02dc012842f085a173c257863f01aa033c1b183df24d90ebe20d8479129e0ebc0a68e5d209a01bc25785cf0e9e48443f4876e929f11e428f86410b9e10bc3e887eb0916161c83643af88f2299c5328e7c856343ac6bd83af02de0ac21d7d04f0563325c83f8d70820f0a0c012841b020e0ac40a58e5d209a12bc2e7863f07723872158c0250836253c4de89b71cba413403784af0b9e1d4431f87d1075e0ac24dbc14d02b63ce24a7c9b7129d0ebe05b842f085a173c25792110c7e051c1d780d4936f0a0c4db87cd0fa236f43f5848b038244b404449b7885e10b42e784af242218fc92282b182323f52083c0430836041c0a5816d1cba01bc257874f0fd2280c657907f1b2d041e1418043020e4bf47de8d2f136e4132083c28300864bf47b38107209a01bc3a787e91aee26dc6994107804a05340ad8cb316ca2da405b924524120de481687650a4e0acc158828f069608140838bca9ecf0a0c43ec45710f91df63be80b29ebf1494922477d85062ae400391910efa0a0c030814b1ece3d7c66d4f67950e2a2c7ed4061804a026408882e700c20aa401b80870eb61d3c3e7806f085a052c2578f66a323010c7ac8cde9ebf42447af82a921b7506c14550918eb636f43e790798fce10b429a848a9ebf021c567c03725f128160378e5d0e9e12bc3f48a039c2e122a4dbc21108ae26da3bed04d0b9e2792059c0b300861df40038a03040e00c413b8a2116222f4458690231ebe4f6a501c0b30efa001c03681bd01462b3c501904d00de173c3a687510e9e18fc6de87490fd20efc6bb86fb1799280e0a59023140628147ed89bea0474fc44b3848a959f001c0218acf17a13f6e23c8e7d8502380e81186408efb01b40de80a31c0601b40de80a3008639f43be8fdb137a2f940ad894e9fb7106c7ed904d00de397484d85cf0ea212bc128863f0e920bb483a83b7076a4d1a7edc14b029a056c4de8f3999562d445a78f388efb3ef43be904c9f7b05340ad8caf23ce368273ecfbd1fb6253c0a5814d02b639f45c88a1b143a3ce273ec70508f24b5473e4fdb825e4fc487581a7091610bc4b385cf00de426c969874f042250da7dec04308362b3c729806f1cba1d3c25787e91aee122c5f685872349394e0a6815b172a479c5f64acf80864fc424581a7085e259c556c06f21361d3c1088a7292cf07040e58e7a929f19ac8264161885e173c0189421046207f44b340b382c202cc13b8031129e28862f68e9292cf044c7ba80f703c6498c8d5494f806209dc103804316222f4458693cd27b504d6375868481670584021806d0166028c65c8cdf1736069c2178211026a1dde0a5909a834f1f343eb8dbd0e960efa09ac5cf041a084490887770c7d02ce0b08007016604d45018a05034e10bc82687d102961fac1408bcd02aa4a9c5c48e07179d0a0623c86410bc217a437841a79756173c10a82112032484431f864108f22f340d3814b02c601bc5c4874d10da2f3c2d191551791069e08a8a05140628847029221129e069c1408da924da259a510c41b17123f540aa9090929f28145018e071c0a48845e7818d034e075c9538da90fce0b946de940c826b253c0978135029601bc84d874f04222ab49ed41358b9e18fc908812f026a288410682110eef438c0c68e050eed288601c8aad1a264f6c3a787cf00de44c42168c730a6a2b3c70240b38086345c5e880b3129f10bc3e687d71b7a1d2c43d917705522126128879d882a0b92059c41b041a084484d9177077a02cc3a48c970fd6381c9538d7c8de311e47a586430de21a14261876fa7b21542006c00d233d058691881608d9b09448bb45319fd64f6a171d0750916021407b82a78b0e4eea10dc53108b505860b082a705c6086c21787d10fd61f5c3a587cd1b7a1b341df8ba08d9b122c2c3840b0dfa1cc2171c42f0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf407b917f00e21d346de87510e921f44217877d000e45dc25787d90eaa1f040de812f057e1b7488e84d9228a1e746c9815f007221ec0428239079a036c6e48e0b23811e763599149166d1df68bb825108121dbe17282a910f50ac60de826d00c204bc0068043057e0a9c19682b100e21d443e8876d885e173c31f42b18cd639c42c384151dd61bac37a8a0b17be16241588be08cd701c43a887d10cd610ba196c0710ea21d2466c8f3d22ee07041ac832d01fe49d43b646f18a3205ec96446ad88a22862331d247096b03fc3b4882b0f690dd6237864084db003403887510fa210bc2e7902100c30034136806085df04447c0902684db0a0c13682ee86cf173c7b842ef8506010c038917f0e9a1d443a784af0fb21f443f4842f0b9e280c22b8d971ee24522153c0710ea21f44217874f0fd21d343ec8dbd22fe4a0c24542819b7a1f64941426d813a5052030c06104ee00c400693ca838301c49f991de80c3003403093f9008601c43a68dbd1e122e9c0e08bef0bea01045f141c188a212042cf849708c245545f140b381b60f347154061801a010c03080b317d22e9c0388e7121d61d343a8917f0b1a36f43ec87d1246e10bc34b8c39228a2f8a059c04300e21d343a887d90e921f448bb842f04a2173c05993f31b2e4a5430640b395422a948ef4061808601845f480710e9e1fa40598bed254e2fbc0b0c415261902ce021917f095e01c43a68dbd274206347d08be280c3010c20d807100720184721874d0fb206f48ef86b322922d22035c4a701b212d43fa80fe80c301c43a88f3d0e9245dc128917f0e9a36f40de804300c221ec154806b08120b9204fc48b054e0212035c7510fa210bc2e7874922ee09443a687d90c1a17ec8a48d9b02be0bbc58891de80c312bc07b814b01a21d443e8842f0e9245dc3a787e90e9a36f401c804308360184245914b010a161c19493ba80c336f4697820b0e6602140c68127016500360b0806b001a198c1ef8283053e106c03081591cba413403786970b9e1d343a78dbd0fb21fa40e09021013d07066bb84571ee2266204fcd2b251a48dc61c91451a49018614f8061197e106c502829f070a052c0a9815f00c232fc53c8a7d18be33043b78e73050101861418060801b05844a9806b02c20034237809f02b2070204fc161001a11bc035809f02be070204fc161001a11bc035829f0c82190c2f085e904da27fc4fd8b971766027c81c93c884db058423786410b9e10bc3e7812f00d60a7c1368a7b27b509b604f81a6801b01ac14f816100da00340de8159014601bc3a787e9209a173c097864108f250dc6bb8bb121360944a03400d80d6058414f800d025e01b4826806f0b9e1d343a89019242219046de874908f209b405183bf172d09b6037874f286e1fa43a6826d1762122c953858710ae2ed2136c06f213609443a68dbd10f60aa43ce400d853e052c0a9815f025e00342e785e10bd210bc3e887cf0fd609b4a1b836727b627fc4fd86f086cf1ab44f186f0801b04bc908864108f22ecc5648acb19822b3463d80b7028e381491093db06fe06346d487cf1cf610b407b84af001a033a158ce07087637947e8416180d60a7c02182b102c2009404e828308aa0dd417382ed282601a4023804507aa0d9ca158ad11edd0ac6035829f0086106c0b082b102b23974826806f0d2e173c3a6874f0efa36f43ec87e921d648dc9468c39228a3ea469442b185060a7c1588043209a173c0308fa919891df67d48d2e8563010c14f815302be0ac414180431f5201842e78c6f19f610bc95d87cd031a36f47d08cf085633314699809910b5058603582b102b20582158c06b053e010c826806f0b9e1d3c4108a7282c301ac14f80430296054c0af8161174e2edc5ca808317d9058614f804305622d946998cfb16d22d9c5b1827725560582158c2b1006209dc74985cf085e1f346de83af9ff621ea158c043198a2b5463f8ad114e608ac95d87cf06fe06340d2842d1b5239ec25780f7001a231a059d2bb195d020e01893ce80d702cc3be86630efa02cc1d7806b0562020c4a9c03104ee2882041c14d08de190432185cf085e1f343eb8dbd0e96020c4df8b89257606347d08bc88107052c83a808301ee06fc154943d05160ca400d801101991df61d7806b0166010c5898b0f12a62f4404e877c92a72c345888953209a01bc84d874f04224f6a4a9c14b02b629946bd494fa2f650a21d7c3af282202ca255c14b24c10ebe03580b3129e09441d7846f0956286a1d7c94f016601ac02183af1ca611445338b9502da482416e895294cf41fc5f143af816601ac4a7825104ee426c53383ae894b12bc2e787510e9212924a7c0b300d6253c2378a6d143707040a5814d02b626f45c88a1d143602dc9634a6d80d602cc23781c108de190432185cf085e1f343eb8dbd0e96020c154940905c9253e0358043129e00c418a9419243608bc00d85cb0b9e17c4826814b029a056c98c80d5172a2fb451184c31f5608aa4a7c06b0166010c4a78e53209a173c9fd494f808602cc0358a67075e2ab482643af837a010c0a5814d02b632cc5b28b69129e0eba533c18714cb114426585a91f1616ba1d7cbed248a0ebc3a687511b7a1d243e89177085e08448538c7e875f439c0378107829a32ca035c0b3020e0ebc04e806b15162a1c3bec28308aa) (ReplayFast.packedGroup 6 0x379c865c7cd0fae1f446de874b0fd6432c01c808724be45da865d3f1000e105466e8039010a432c83a54299f2a3452a11c7971acd50861518df11879506e7488d14a8132f3c9f880070f2e359ca048d7d282b42fc32b8d15007250367fd9116a8132f3c3cb8d671ade50247fe8d14a8134fc40038dd50e8e1d143a487cf0fb21fac216842f226a122c25785cf09b2161c8108d791aee13f408a8cdca7fb09647ea53f9a53637526e0c4511b814fc6241883908e230f42378d7d08ba4fc4752874d20a635ba9fac48310714fc669f93f1268e359a9f8d3f1012e003461e53f1a7e235f46e1c4511b854fc66eb8c3d088e010c6b34447888e47da6ebc02b1bad4d1e0199346a78b11b4945c5a908a2457a222c44525154c762d4846d09964c723dac41b0fd21d3c3e7845b0f6a4f1403853d79c0e044496884af27e23a346b393d7008210b424687cd22fe36f46e3809f0586105469f53f1a5a212bc70387e90f9e4f6e746842d1acd4f5e6b78e0719ad3f360148fcca7270a749c94fe5801e3f929e8ce5922894f3e1d5828ea797320c0ce8d48a793003c00a80649dfb2aa477e53bb802e004403253ad852a0a7469953a987c241529cac041188129e653c8074a7030a8c14e8d009dc7026c77142d585aa021a9acc16b1d094d1e22284cf1e853d8e3ae87dd0e921d6c3e79145085a3d8c83a531d8a3e05bc2a852cda59a203c3ab90e686fb14a41be5199832e1624283853d100e203c6f48dbd0f121fb404481cf0592484a194ce1302f641841949198a637173c18f531980564c560bb8e84a6031dd46de8864a593106c28692c889ab135437852c98f1a1d348984dff830637fa91ec48527e918d62c78657247a1fa475b883d0c694b1e2d2915ea557025c6e05299831e3e82420c0750eaa1d4c4208de90bef17dc31b529582ee02346da430b869e0c2a940c6b30b7e4c6a933d26705320a5468652679a6e0a7c6805265a58a194a924c031062a08d2923c42308e644428e2c02704620d8413c8f6f017525a66f88fc702ee02a24b2c96d12d20b244b2510ba21647f28e0c0f72377112c281506182f6045483051af8eea04c21dec02505f20bfc08883bca3570be417f8e469bc700946f1502fa2fe01c43a887d1085e1a5c3a4874d0fb240bc6e9519f8e0a4e528cec2f905fe00ac9c05191823e3ee28a5c479222144b6341833d219b139c7dc508d895e41b608f84570ec1412682484409c0311dc700504f8e9a1d443ec8749087e013c22584d901ee3ee281cc44b0ec12d8e2f58b62a06711d42f5863ca05f4c9c8fe502780460bf417c827d04593f6e17d8f209fab195c91543bf80da121c02580a327e20efc245896700dd3ef626783269f5f3adc2c781510a1a48f422d86210a7d3eae0c78ee51b7a1f9c3ad8eb70072163c0a8850d1dbe48f429f80090c42116a7d4c2fd05f64ff20efc339067a0bec17f814103be49923fec7fd0e993e0617e8f7185f60a3a7b3c5f308713ce606d8f6a9e331d3c3e7874b20053b5e265802502324c52767c14d19493a763c181cc86fb02dc1be93008a8705742a147f38e861fcc25b4e7d88161ca2739c6a70d09397622d936e9ca7173c21c4e43910a2e02715c5cf25e938a63e789e29c3b40845338e0b8bd2467221cc033099e112c21c4dc9829a32726bac03104ee0c546ba45578066061c73084d51d2a11cc2f185ef0c123d2c1728557076a1bcc05c80d49aeb035400d921a99270c54018803b1ba6013c12880f71dae486a188c28b051a006c008820306e603540678311211931ee106842e97ff218435e4a7994f21d425e5c5f316cf112c30a4b6580761fa43f387eb0f9e1f643a4842f1e3247f25b1c44b0c1d2cde257843388ea112c2194b13816e4c02587c03b09f2140c26c80f7088601342fd82510c252b461ad825e8a871b8c2a1477d8a3e05d43be43eb87d63eba565c44d1cad2ab609180629547238410988ec950f0a941518d0c94f31f442154a758b1e1624609410782b6041a539caa3154e0d2a3b6c7cf0ed929b6849926d0c7d299e2658d628e070a3409c920920b11bce37987028c231ae4337867b0c21288633c8e288987130c05c80ce93c70c544f14a1b94ea056c0a68b9093c700c44f14a1982f21c148cc4a05940a054c0af8cb2940b325c0aa8d7a94074ea464b815918dd21160ef81468b3317ec6f642b188da0ac42cc874d0f9a2112139c4af2199099e1398267069521960c78865240527ee4fd815902be33ea4fdccdf02b635ea4f1c42f085a173c257931c937f40cc6e64999824e002a4a9c1152375216e0b49220848f091c125834a90af44dc92e44ab88f218fc96a84ab0aa9208624587b58fd21d3c817477d86f248ba171c0390f9a1f5c3e88dbd0e961fac17143758a3e0604897432d8b52127a136c15510d901867bc8fd0801b0184006942280c300349d6806106ea09b2158c4810b324f42136c061001a01b413682b101460cb43be8ba117ca056c038917f209a1d343a98dbd0fb237a42e7863f0dba4a845ee9149228a3e846e3879da50238bc192477d80e20efe3a887490e9a36f41df432d825e010c15f82a7065a2e7c8758bde865b4fcc19642b184da018400682b122fe1df4038874d0fb22f748a2811526b11df603887510fa210bc2e7877d0c7d02ce1ac803910f6021411c80b28efb)) (q (ReplayFast.packedGroup 6 0xc1e183800708a235c4183800713f616dc68b846d08e230fc2358d6908c2117433c809f192e2f4404d849e992f0c1c00385b71ec63e848df818d1e4a325a33cc307000e16dc8aa86790e9a01ba4fdcd17060e001c2368cdf08e230fc4fd806f0e9a35ec04f8307000e167c3ec8dbd08c211746bc818d0afa35c426c80411b8e41442214d7b9b7a3e8a68bc307000e33762da915e92c316d44b04b11890220e2586cdd7000d1f969a380068ecf096483484a10ea2000c92d45c39dde3c02253c7110c990c1e1838d69094e1cf461f44a7860e35a42538cdf21d63e0c6bd44a7894e35c41838d690b862f440208f590ece1d346de808705521f941464a03a0221d823f2c4cf1f964b4422e91b08ecf01d47b38efc8b870c1c6b4803b209e01ba253c4a719be0c1c6b485c31f0628122e1c033022a133c46344a782960c1c6b481bd1fce280c4fd8e8f1cc2147c7044307890e33745e887e5060e003461f4307860e325c66e8bd108362c4458684a719be3aa424587e90fce1fac3e78dbd0e9210b4217907522ee12bc01c90d5010e03dc1ac82390336066468b87670016170c10587349d53129c66f8587090e33745e887e50126105408a93769a8314648934d17815a00ac9ba44a799ba2f441838c971a2e435a183c30719be129c68bc58d0b1e3502253c16b09160c1c66f87e71b7a33745e8803921aa17d40c68ea9013d0c1e092848719ba2f443f2841b16222c3404981651f7e00e468b8f770b0e122c86a91d90fd21f9c3f580db0f9e36f43a4842d085e021c02883cd04a6096c10587670e6e129c1834f7799ba2f4401c8165090e1f940498f770f9e10b425781150056231a803c0b702d63ffe292818d02853f9e05b8a029f47065c6bc4cdd99ba35c26becdbd253935e67d08d709adf024c6b3c1771fcd35066bd8d3f9d7a027a68ac0931f4533760208cdd09161fa43f387cf1b7a10b404284af20a6121404f85f5033a337c9688c9699bb161c61e809f19ba163466f4cdd88ae047c8c08761192b13642579007228930f60208715090a2f3e329864d055217ec82547e59a82001c6b88bcf0fca47f49b0809e8fcb00e45e791fd0fca1fa43f387eb0f9e36f43a4842f085a021c6ea8697055641023f2cbcf23fa17ec89a848b0ac63b94871875b04a21f943064bcf80721f7c3ee874b0ec643e2002cdbd0f1a00142fa4b0b8826411a584c1b106fe4a2233cc9fb1c0e2812171c1ff1c223e0496f8fd1057a0aec33c8a211ede4d2a0b9ce071919027e0b98c3d013e35bc02082e31ace21646be844f08723f2c26781190be6117468a910f0e9a36f43ec8dc7055213fc785865092d3133c3b042e382e630f404f93f1000e003469f82e319b245fc038905f0cae12bc3a785cf1afa40843f48d791aee41b466e42e382e630f404f829d052a35f41ef8d1482e7027c171817319ba1dbe046811f0b8f115c3d84173a7e2001c3b78d7908f6171c69f82e3013e008c0408173192a063c9038d6f1afa3e8432b92408edf0b8c3b792071af91f4e3f493010fcd1dbe9f880070b1e171c69f82e322ba1f9c6de8e110552371c6b745c79d220b8e68a943327e2001c1718d7d013e35bc6f387cd22361f6469f9149050617ec197c4570c250b8e04f802308fa0b8c9f88007065e359c6b785c71aee27b46bc45c78fd21f9c3e79053085e173c80c449d80464d62197c859013d0b8e7ff8cdc841310bc3e9853e83f717b4306409fa0924fc44b480a3037a30f45e7803916122c2c04f87e90fce1fac3a78dbd0e9201c4037887b010a014402783cd0472036c1ac878b065e1dfc0d18127025607ec20e8d6e83f708e4005878d0412171c0fd409fa7e2001c5e79049093a25a461e80a3219635f43b79091007210549ed8d7905c61d3408a8dbd013d4f6e37d92d520dd0b8e5e793f1000e25a461e806f2092028c24e876f082a0b8c24591310a6a4f6c64a476f82960774037909b0e9a09446de876e92d31274824809319ba2f3c8658d7d27e2001c0158e8502d642f464a90d91af1127682493f1014a12744b48d66893b4fc482480a91a7e02945e790cb1afa424401c94311a2a096424e543182ee3e6aa0ac47b02fe3b6a865cbcf2862359c86594151a7d432ea188d67179e432c3f487e70fd61f3c3ec8749085a10bc9968d6ea197432c61e9049012633749f880071aee42f46bc543584b245daa19c73d1acd4d1612887cf268950c6865873d187950a62468d7320e9432e865829d1a7e010ca148d66a1972f3c9f8800700e21d343a887d90e92432c32b8d3f0086359c6b791fd1ba650ae2fd82512847112c30950cba7e233640035049979e4fc400390cb212235f4a158d6708ee30f48249422a8530a8ca14541b882a407a824d42b1ace11dc61e90911afa00e422e941b00e21d346de8087055235bc8248070a85742446be93f1000e1174a158c3d08f635e4a0a8d3f1ade414c5b287cd1aee379c66e8fa31a2950569f89415000d50ae9f880070086508e69f9409853a497e32b8cd8a12300e49f8800708c22c24585847908fa11d46bc8c3d1ace43ac8ef806f2262052c64a8e05031a424404250498e9a1f6482450cb979e502469f925f110a359c32085cf219610ba800c7490fa240048bb542180223d5a92fd4091a7e2f3c6be925f2845506ea10941aa4bf010c61e8df91a2a) (q (ReplayFast.packedGroup 6 0x331c04a846b823e11344b444498922309c0de80a705c634f404a802908923d0c25792cd013e11ac963449180aa0252059c6212541025604a80b301490cb62d28f02816702cc9a38d3681672ee404a8c2705c634f41968cc715b23204059806f00e2052c05b85b7022a34e42488f770062033c257842d1afa1f32196c095037a028204acbb9065a34dc7de80071a7200e404a8cc708e20b8c69e841b15ae2c4404f85070bea162c40c920d032e1d6c3ae875f09b643143e7845b0fba205421691fd0ade12cc36592809f7b0cb4222cd37090e43fa196cfbd08a20cb2171c4451a6e0b8c8508c26888b0b8c6138ebd05c6309c893808d198e1114003809f20de34e2893c44521ff04c469c5085837a02a2222c2e3184e02540488cc7177211142528d3685c70b8c89390ff210a34da893c06d014943fe5dc806d03aa0282171c2e30136331c7b1cd391ceb41fc7b142e385c6001a2cecf831a790b8e01290ff07464ef49b5801b00c10ac6012817b1a6e381c2ce82b1060e1ce467f81ff00c239d422f82e2a1ff121c03680a69ec70e8c640432d889634e40988d3685630ac40038c811ec612bc961815506590ac604d82b09ec732049608e4f9a7a14be0aa90fe8923381c04f84911772026c968800709bb12bc9ba842c892314bc26e846509223c947b1818d1dc913762378e4e83ab02cc613807100de052c0ea809f224e1d143e6907522ee10b421780f704a212bc2e784dca24f36f48df8ee5269232020eac1d51a712b6656c8ad722621d343a88dbd0e9234e48388dd2a07f063479240b38ea21d243a68dbd037a2b6456b9075016645da801c03910313ebe23888388937065c73d42b188aa0ac43c88c268563010424d82b1090234f404f8f2f198e3e268738dbf0be91b3e82d85f4894b129461384712515129669c804b026212949e28d3c894b012c098815b21ce413425292c2865b132c69e42b188a60cb20eac519056104c67d7800717721b3c246848b0b0e04c42978c27000e00ec20e8ebd013e4dd4216842f095e173c0ea902119020c1c30f90c68d9f2ee47d7813100761fa43f387eb0f9e1f643a4842d226a013c2d684af1f1114be098852f000e123409886cf0e8e1d3c3e78071085e173c3169021060d1b3e01d8051009e04c40bd81bd15b22b5c26586cf085e1f347d3cdbd01652c0e23c87b5a0761902367c03b00a2094402780f70b9e1b3c3a8807109bb084426e46cf81ee1f749ab91348a5f00ec3f487eb0e9e1f3c3a4842f00a2400c0bd81150996173c12884dda07e33fa098c0071a7a04c461387b5013e381c640913102aa449a098c0071a7a06f401d841d09ba027c87281310e8e1f6c027913501ee136458184af24e504c656c8ad70eea1f3c216842f095e12cc258852f0a6a05dc70381150056033c64080ad201e04c422d83c90b821b3c7d350e58076122c87287e90fce1fac3e787d90e9210b489a8051096203741ac936509bd13760de803b254e16243f487e70fd643943e787d90e9210bc8fe913500a216fc26e823b06b24de27d7c007177200ec56c8ad7198e3ebc69e90eb1aee163c61387e90fce1fac872802b1d6e1f3c3ec874901ee10b421791fd0a16014425784b309624b946408151268614fc811c6c725013ebe5dc8cc7000e42f4613849f0e9e408c0374bcf80822f3a004c18f1dbe0214004875b1b7a1f9c7d74b0f82aa01bc3a787e90ea21f44587845708964ddc5e3848d227e4b229bbc74d1b7a1624770809e961f14340aa937f0ea637a43a887490e9a1f642c7858726ee15042578503161e045466b537f8e9a36f42c4809f0b1e4e849bf93a91eb2335c9fdcdc727e30aa441353a982c22e6a9d0c65723414dfe3a98de90b1e05542868bb9198e047c3b08ec726ef1b742c48efb013d4d7e9868fb925d64d7a770c4851dc221ea9bac7cd0fa236f43ec87eb26c33e848a2856309154d666de8749016601429a5c2b5051908fe11f8020a60309f491a51d5899e475253cc5d914f14bde13e93faa5c3052c742505d82be4172955c5ff0c1549ce21687d10fd64a9c04f842d0f9a3f4e6de84850e2a3f4c329525b801e00541e9870100cd490638c83e10b0104d632086430bd2178409a4fd18db23f4233ed0051bcd17de75b883d0bed19c6338867d0bf13ec67d886be91031c2c32d884d11010cfe19f8333050d47860ce90e2a3871f4c6bb518383063f1a893d2c3209a1d343a887d90e924cb287fd13121f34b0c826874f209243e287ecfa121a6122a87cc7e909151bc626586f09f233e448a450cb8f9e43fa857c14d10da1d348e1509189964b82837c0411d511ed628387b5254d41460178477090a170a827c03b21c9412e240849694f30a8c53c504985021d322e1c4230b85411e29485271f0d3f9e898815523c13ec68c1865a9c3308e41608e189f470d8493646e984824ea2373c6e70cbe1ba21fac6b306a608ec1fa43f385f20d841a5432187ee0c841f94f9d83ce105a71ac68f1c6a42ca7bbc307230a3bf46134ea9a51a434c2fa4ea38bea434c8c944d588e61352585c5b91615382623c906e9af711448f94d7980624dfa6b8c4cb2741093e15d824e9a8316746a04d6988e24aaa68bc0b7215d0c2e34d830a99bf11f492e4c97890a3a8a61fc04525ed2f461ad927293f712147d846798baa3e7224fd0eb21f9) (ReplayFast.packedGroup 6 0x25c4018bf0910700ec94d805081bf297c5308c691c762e0c70c888317e242f401c8c6b1c7a31bc442847d18ca3ff432086430836317c2e780610f4210bc0fa87cd0fae1f446de87330e961fac042808701be45dc95383cd06b2094c6f94e3d8e7a3194748934b18be319c1148de7179e4dd4636c48518d9220e6348e3b17063864631880318de0a944414e3b85060ad486d4e398506023c91a4e19a462317c70c8bf119be060c015918318de0204632845d1bce1f348298c669c3348c462f880318de0a8c441ca5f14c20702401c885001a3192387c6fd1df51b6613e92fc8ad303fc71d90b287e307241f8413d8db204f4891444587c23fe21e8c56907a211143878803110503ce079919a820303740804e01876242ea6f1ce63010d09c6257931a823b033c0698315031501960328047008a4db2032c06300ca09c408e4dc98072431a4a6c197129934fe2578d7a9a7b141c2c4900a9a7305340c7894c9a6f13c439849b7854e3df43e789b699ff11bc66e4cc7812637c22b6c58b0ad90bfe17c82ff1bc532ce1a88e348f5f00e4316848d222e50a491687e704720d646de87af1c3126de01c8de7085e18b42469117285248ac3f3823906b236f412f87af810a1e54336c3cd01b61eba1dac0390f41025604a83b50cda090c4db47e599a21f946674c81884e2ee2613ce6508552c4e2928b129773108c22f86430bf129e65e8835b1c7919b604a83fb08160d8c53c938f062a19b427b941294f302541d48a78961f33b47678c4c87930f246224b0781522b6405049b787520fec583481f98b631142ec8c20820f041c4db45958d16207c2ca4b0794f24e3a56cc47101012b5e9d68c5b052e308254fcb1306fa411253cc203051d091612286149443008c0c44245848a182a4ddc0231d090f266e48ce482530f2409445918d7a207c2c849b5917e0082422c49920951fee7348a628fcb162c2c48ccc8f7733942c68d868cdf1af43dd8a62818b11f431e4095812a0314146466d82320a1a2cec59d060e05740ab8c6e8b3b0c1c67d814f196513562ce84d519ca053c64e459d9aca32340a88cd489ab05740ab8c6489331174230858084933ccc04f40c584920d8c1ea80c4849312641b1831d0cde0be46fe83ff212602546d4860d028209241484499812a3c82248c15902a63192224cf13000d11162b4832484871adc393423f81c215a43fd414187aa1ae4126938e827f21140a0409587a60d8c04a80c5822a105a04ac3d306c6025418e866f271e424c13786010c19030656886891c721af204ac3d3022a03040dc80c50b420252062c36307a6045420b80c5271d02561e98115018204fc1a381ff03723a7c231809502320122060c0c106c60f4c08a8417018b07fc83340c186c60f4c08a841703fe03dc9c78a212246030495d8e05018a119c23085251c22025476d82db006e3a4c2e7823f0486161c39292d5088a11245148a57147629740cb86e3136911262248499153d112624c8aa715160a9437189ba888b08fc04f8a5b16c22dac158c2a50dc62102121c6b70cde1c9c7fe8706847f08fc5148a5702ba28ea11fc23f160e056454f423f82b6057c54541d58daa448a05fc35b0ff5026e928829b053a30d204ac0c5017d01e6121823e80b3025404d8cc700b234dc70080591a6e167461380591a6e01e404f809b198e04540199347099e231c0038c8122621d3c9b7405980f2027c0ea8d3d0892001c2c480591772026c66382b1184e111421684af022a00ac9728c81033a4352222c079013e075469e84491e92001a158c059089201e404f81d51a7a001c2c48bb90136331c2458e71022a1fa43f5874f0f9e44c42168c81095e231c018900119fd016e84d805b00dd07560ea8a79184d075602c90ff00da01645dc809b03aa331a03cc09b198e0ac40038eed184e01e469b8e07190201645dc8ad903aa34f2158c059088a01e63f280591772026c6638e071902135469e80951c02309c898874f0fd21d443a4874d0fb234e48fe8dd30bf609442458b63161e0c1a02dc7510e921d346de907080b301e404d8cc7012a016402d844d04fa21647bb897480b3026c66380591dc6001a02cc079184e34dc04d8cc700b234e470382b11c9e320202dc11f1f59016602c809b198e025408f866c80b3115c04a8059013639346634059808a016402d849109ce12a404d8761198d124604d8fb9198d01e604d8cc7004602540bb80788263115c171409b813634f469c8491000e04c4613804112d33aa469f413192d234dc2488d390262026c73a8d3c8923026c69e849117722b5c7b18c2695af026c69e8a79812a37da248c969092234da4b4c44b0136398469e44a5831e21b474e44918136129469e409b8136001c224c09528010b8e3808f8e813735dc04a87e90fce1d3c3ba8dbd21ce21946138c81005605ac03c40959a72025404d8c270122001c0468cc705c634f46bb804123861f9c7548c811b7a027c0b580b71ffe3e8204dcd39089234dc1718d3d012a010424880070136331c873815b0e9a1d446de87d10bea114c04f84810b3e44541838969085629e42e792f719fd25a62cf809509bb12bc8eb4491889234dc248874d0ea21d3c3ec87d10fd210b4217848b1b7a4a0a248c4491a6e0b8c69e806d090e029c8758095226201bc640814b27ae137496844498892)))) (q (q (ReplayFast.packedGroup 6 0x99e0a58267171e276c5328b9102be2e2420685bb08a204547dc81ed0af21cba133c26713b7024450d81591712275626585ab2349099e1338de31722057c6b38b8889af103480f426784ce2e1c5ca854d1716131608a84cf2071099e0a58de31722057c5c48b9504ce195c2628b85062a276c4ea44c59bc62e440af8b89081a2e5432b90690e9e1fa4909930d1725099e4f889ef053a0a8c5c38b850a9a44ec31f8b8b09ae13141334de393e227bc0a58de3172a38245c3854d1f062e2a704d4091729378e6f18e088af315e41f292789c3344f48344df39d4a39bc8ae4de39c1640826b3c40d0dfa407a3b3c0f7052a1d9a63dc335066606e231dc63b08d131ce1e983d5052131be180821e98d3117c2318838894f109c21284630be2180c253868498cf1bac37a8ed8844305c47e3405780ae297c11042098c86190436e85cf041131961eb81b898c702148698d76961b0a0c91a49699d6e441c29f407f80fe344c6eb800712d2023c0498bab1972163c01c90d721aa3aa463149699bae001c03f8d1312d211dc6868b0d1756319465c80231aee470c3f48c7302321f3c85892e498cb2c349f444898b12141c2444b0d9bae001c4b4846100fe344c6b38cb91fea43640c690ef18e525a6015807c80ff25a403f8cb892d32c346fb808f175600e44b44c6398e6401c04f4c618b12141c9484c5f813e2fc62428bcba0a61f325c1c28301323dd40324a7382de147c95d8d170371298614b8058944300e49474a01a54e1f6499649ab80c2190a3c8c16b20e51b2623e846882531b2409443bb86ca0904143437783ae0282133c31500664f7c06a9249243602e405a84d704ce0fe41bb83ba8b0717cc225858284e717cc89d42698a6230540578307052633141068cf7217a33ec13492a719fa121438a8bcf19e109a63f38dbd253a33c2106c47127e902c68d7875a815f14c460a8269198a3b2c048918319d202bc5d380b119ee09648bb90010e8a1d748df8cfd0902414c67840b184b22804161922c815f09a46628531182a460c6748ecb01221e440118a2119ee33ec22b81830102117423080af033a162487e8cf0815f0464286804b083633f46788041015e02c4093842d085e14d410692bd0915049e3e687d122aa1fac9ec40b1815a049c06782731f4102be02089ab01fa1da470a8a61015a02c405780cf09be12bc8044a6188363f0c15480870eb61f3c63d800a8c1f0a2c146820506f64042134c531182a07fc01682692486183a134c2bf005a060c97e931104d22c1a307c02d1e42298422f860e94c30dcc53981ff005a038c0c193028c1f060c04045318c1e0a7414c8307052a331489d829d0c1e0a546628a610a623cd46744a8b81e630fa298c29d0c1e0a546628299060e1b6414e860f174e173c14a8aa1154a14c2530c295053a183c66285f319d20a743078cf70b9e33c454c8041085e0b0c6f14a5fa5fa02d413c463f86f63c82307c299052a183c2f5863f0bda32e452f9261029629f47c085e90bc21a141bd828f003640b44de922894bf3e042e78a5f06f2149c05e81470296413252fc5cf209a1a0433a8a7d029648a423c87051e96419231fc5ed1975183e31f829505321bf4307485d900e3b1a3bbc379051e081454f460f997218fc7088f2107b607fc5458f8100c2190422f8461006208c411a825106c209048e2844517361ddc7024097829621b2048c09718c20244307885d14c231bc1ef8a5f18bd298642e8091012e318414b829b18be1b64631485d812e3184048885d18be0a5c637860f14bf0a4c66f8c62940300e48008a0090bb2e0c307809718c21914637885d08e2384463482a90cae459242ec60f012e3184048864518de0a6c63181831db519167908e1108fa3e6c2f683db1c021912307c091012e31845f88295053a0a6462f8c6f18c611be0ff85ed24910d367e091768123024462f846f18ca0d347578bf0869b319c0488c5f08de31941a68b83007639b41288bca88df11bc0488c67069a2e0c3078bf1012e40bc630463380764104220446f88de183e0488c5f18ce0d345c1803b253a1d6c3ae8dbd0f9e1d243ee87e700a209443078c6f0bda4c7a307c34d1706319c8fe85fb012e318401d805104a24464634842f0b9e1144307434d8122317c1a68c670f22025c6308c69253a36f43f3848d0cae481c637434d8122317c1a6846f9be62fc2223c5f3089e18521a6c3df18dd037e05094008123037c6348483012231bc237883881bf024463780df17e2025c63090690ea21d246338dd5170621641538c6481bf319c0488c6f08fa037c42e8c6481bf0244637847d01be34ea048cdf317e2025c630809118ca0d345c1911b0f2231a21a6c097217e3182048c09718c2319c0488b8304b20d347ea8c68869b319c0488b830076025c630825900a21d146de87d923fa371c2fd82a909061942048cdf317e20d346348091088d0d366f98bf108ee38b42e78c67012e318452f8a610cae12343f487ef0fce010441e878f0f4e36f43ec91170c663e848a29149055a0aac30b80e10bfa20d43db8257043e0d3416c4df3812e31846f9925f18d137ce63384831b8701c4829874c9ad3121438a8ecd261931b61e68f3898d70d647b540df8f9a4dd46369052812f025c06f480389ca06ca04bc451012e31bc9a38c65008635a45f840979b86) (q (ReplayFast.packedGroup 6 0x228444783951cd5031e03d82f10e3e030c35c86a3084e109417c86850daa031c361838d10be39a438588ac871b152c06143538cae001a195c39511c50c26737828e846718b448240c7878e0f0448b407b818e01ec1788f81208a1cba10ac29b04d1031e06382f10d46224a063c8a905e21a7c343807b216644541a888610f560c2406388ed072a246a063c215111d030e44b807b84660bc400f80130032007444d807b037a030c0638721110e22b44548725113e0cac330889d09d62262061c0c300f6004c00e8e4680f70bc4119889b0d42030c444888b08be004c03d801f2096109c212838d11221a14198835291230cdc1a184169117117c00980c300f608cc1788427084a118c20a840b1f02226c44486a1071a45ec342438d88ce007436a86ed028e3d02061c0c31116032444888a9110e224c44a888f06ba0e3471a489185e2222c3508425084e0bec36a83b30d09030e11980c31135222e119889a87531a84822423387520944178845f084e108c00f8013084a006400e87210e4a229c456889f11521a34195866f112a0bec36a807d111e0ecc1668c670d0a1a7c3518233114239cc3168d211a16003461243b388c645ea195c32b11150ea644684630752447c32643a98e420bc21a9c339082d0cae2ad8561220e2272178c2f1084e109419590d30752223445588a7112e0d4c39488a90d5e219c435884d0e82214c44a8e210d4e2ab432c43a988be0cac44886430752007423383b3028e3fcc8698e7f081a22ac464888919a630cc0a68c8a91234abc195835f1cfe0f5420b90d306560bc444688ab0b721c9c45488910c920304306820721250cae19590d385e2223445382cd111d0cae178832b111a224c107888e86570bc444688ab1152224c859885f1cd20cac0604f3f8d1e4452739c88d1126084c4504aad9e7e22aa445c56511150bc645582f1119343fc45343f7884e108c46442f188be190c1784323884e109417c8e7285e30bc41c290d311560c8c89182a91cfe117c211801f002601f44538897111e0b3c14783791aa6352c6198d59191622a483d852f06ae0fda178caad060e0c8c17888ab1cfe117c009836100fa03bc6d6c8e5072e2382556cf810032448c1208e7f05e20a1c191869100261ca41f1845715590c8e73f82f11156117c3218ff3003e223c14780ef0752224c19188a881df0c1c77e80ef236d0c8e1cd8cb285e322ac1038323044e22a4447889307360bc2348c6b70e510c8e10388ab1142447c34888a31b5a22a482087e3064621843574f3f914218ac4534317884e007c0098425046a3cfc18b512388c6194488fc607113144561a89124a20f109407884e6927f0d7435f493d8c6223d449e88f08c6318c4317862d127d39fe45588a71cfe43fe317888e9cff0afc45588a90d121af4433884d0cb2229a195c32b112239fc45650f988c61942448c2390476224432488a2a1b70e5c1c588fc90a70d4c1e0838b10a5435e1e0838b07dd434e2da93b4a19730443718c088423081c10843bf837a0efa177c2ff05dd42ee34d830886ef0b7c1bb5081889a4752240c35d24ed0cb6240832c82530e4c094507389064452551c02b25c904f61d5813c8e0738443814311a7120c4250fc28526a10bbe04c82ee926b09f49cd48d588f24f6a45ec11526a50ef61de8a1e8ff32a8c46a88cd042a232a3d6c19d01210e7e8e687f90f590e461c888b90726238a1c8c39f072222f2108c4270846083c108890d127e232635385f8916b232445a8945126a447c4844233803e004c34f8232928f0f54a13493d8c5623b2132c45f00260992318c93d0c62251a838c3a9051d099604081dd00f90986132832304c12a8e551820f04222412833c5e9084e007c21290659c420a3a825c3ad051d411635b86d11db140e69338c3518520a4c60d502f80e21d3c7be502d82aa3232804d0170bf9401e02086ce84671a8c11942cb859e0b2c496860911b13ffe3ad90cb0eb93fe67fc88e5071a23fa7fcc389070e23827f9c45f002601f27eac16b00c11f4e2c787d29f873de476c4fc1859a23927ded0530fcd108612a825d144210b421780410cae446495f910b222e1f9c3f586b30e1a0ab46de87d90e924cb441a84211dc93eb6336879504bd3e6e216917f22661f3416191689f1b43e403746338d2e09543ec86329eef24441c3890086d7044c1b54f75823e115c8a84f6385323fcc0384f49800636f47f84e3f81ba0d7471f86be9e871d6c3e7842a9e7301040cb80851e6b420477b4f33884e3e32789c2b9104d3c0e15e828a9d9f00a42268f8e9d9b0f5416f8e9d83c63b52749c3e705a2259273ac1ff24a539be36a8706815f02bc66940bb808a02ea3fac35d1c7e46e2080c4a302021fd425b43bb847a410216dc2db0775214e16883ee8f93214c2b743f78c5e0b3c1fb87c90dcd152e1ab86ae87bb152c706413982720f747004e6b842a0bc2732c3c307dd398e76a838505e1393e16092708ee3468403a466186ba037493b87690ee2385443584df0cc21afa726c70108ae458a1a7c34f0d2938f6359823d0cd9093635c824d0695382660386571829378e73592da94cb1934126865293e30a7c03847d38fa6123a131c3c304720d4c13149ef8dd618f24edc24f25691e961f681590f49203635d85008b7749a490945798a1a055c150880d0a7d) (ReplayFast.packedGroup 6 0x24e403d84951182077417081d311ba01ec22f864311ea0844727854705be23ea170c07b03a6079c49c82f1018613d445b84eb126e037424a88c103ba0b842a3449586ba072c2b4432b8e263942178c129092a0f6434c807b00260074178832a8d3304a424a83d900f6007c009801d1d3a1a6483880d48d3301ec094849507b23a7400f93ce8a8f01ec22f84631072151a24ac6b103cf01ec061849503ce1a62195c013003a034c1958ef28d8b0cd478346b183a61c9a195c013003a3a62178c1dd019d074e0e984510185074e19581d30e5e0bc403d81dd01861a6609485468cc32e545f691c3174d19666cd858f19e108ce484823311c10bc619581d300f6007c39791c705e2030c03d854788ae02a21f7c33d09cd0bc6178845f002602021eec42124550bc619581d306a60bc21dcd17b18cd0d4e20a872e86570cac061801d09ee004c27880ce86570cac35185470772007c18482f908be319c32083370bda424a195c0c309ee004c00e84f101a50bc6061865900f5074e1f786b70da2031c061807b08be007c00982f100be182411a86610d320afc05280a9067e02040de816503b6074c1328e0107ba22d41958353060d1a6633080130d6e1b44063801f01860bc4304823500f6017c22f869900b20294054833f010205941328e0106551a6603d801f04890cae7fc890f065623f2330c6b7084e109432ecf810ddd196622b80a485e31adc36880c707de43742f4801f05e218322f4c42708464e622a5c4f501990fbe061845f07de182432043ef8d6e419c30686492712319a1e8c46708c61c4c2bd43958bda27ba190c39512420c8447f439587a224341ca88f487a30e646d643b79c62001a1cbcecd05150b461688fc0871b1ca439383651f390e262dc80a886730ce44a443698c0a19321abc8db196623321a7c7010c29031e2138425018d0ce64a2862f11e50c86180839b1b590bc6324828a848b0b7414542398e220c8a109c6a7084e2ee4113861283931a7c82240e9918a441c49240c381d2030c39781c901d2030c39841e3908e19620e4cf8101d2246449790450d3e1a8c4948901216621843d5869911cd03a60748721025203a4061807b08be118c24b892f03c6072417c83310672240474e841706a222cc0de81d7118a036c2b441e380f6117c00983b7081a020405341c981d224cc061892708c6117c24b812900f6109c00984250032072410994130dde3b340f18067082602a2109c365084e109423181e322f61bba0f1c3d5125e01ec76684171166075c1ae86af118a217c2b28e690d6107262318652825304a403d40e980f603a4094c2df255d03a612281c901861adc213842501d223dc32487150e22213c273833d0d0a1a9430540e9848a24c40e4892f0d120f6403d80e91d3a22cc49f885f0f7204a40f18416825301ec233801f0026006400e81d703ba23144da8143025208a448841e3884a0cd438a84e681d324c44978689125a118c061845f092e249c1c2840d01d222cc49f88610c86239c408862f015e0b0c6ac858f0dcd03a61228931039224bc49684630186117c24b83d9124e119c07b84ed01d2078c491854f012a233c2998901058e08e46a78e63042629e401d87a0848b0724122892b059f192495742458186118c22f8497213214040f1c07b05c201740f180a883931c9c061c0c3125e072449981c306ae0d741a889191166240439284f3012a24c449180e901ca24941e888c4838724bc496893300f6070c48c82e103ce1c941b289310d121b1435f885f10c239a44088dab11ee0f5420b83850719070e497892d12660f9c39486af10d61d04167838505e2244417d86d50386240421384250d460d849368685044e0d241a1824485e30e2447342cf878e0fbc16788e68393030c497871f0e4624c448c868906ae1afc430886b0f561d0417881c906c20da448088b3072e0d3a178c07b057e0b7447388f7073239920e4c0c300f6072402e892f125a1c8c48c83570e3e24c43448427084a1afc43587410a960bc42f685e9050e3884120891111ee0b2486b42f1925a030c497871f12621c8c48c868906ae1afc43082f110d61d044088867109a01ec02e88e707320b3c19086e71aa619745e28b651aed152e497868906ae1afc433884d0a9624b20e4c92f125a030c391891906ae1c7c49886890392248c35f8867109a152c497871f12621a24391891906ae1afc4358741084e10943528e211222435c16588e6839322cc48c8931125e24b493e886710c221343d59121120207242a5c9290c5624b4305864911ee0b2432c41c98d4e089c64040c3925e185446780c312321c94391893112661a245e886c510be218473488111b5623dc2da83d500f60b7c498892d03920e3637282f18c5e239a0e4c07b03ce004c00c83851d3a019c05440c3919e0d6c4968427084a0b447c080c312621a7c38f8933078e1abc435874107de504c63386850dda0e1434f8e6f11ce0e2448841c3872a239a09cc01f0026006400e84f3116607240e189b5118a032409c8f7681870f9c1ad892d084e109436e8bd10d221ca4430886b0f561d0442989110dae388419186a51202248c1cb90ba80f701ec17884630e3e4e3406188a8818f0be435186848187229c45180c7071a030c03d82f10e3e22b4449888d078e3ad41ca888e871b031c06186051126))) (q (ReplayFast.packedGroup 6 0x2cbc598860d062e34841228307003201ec02f801f05160a3c16d824105ba0dec1438ed906c234dc35543178846030c03d8b31084e007c0098425046a09dc145828f07b60c5c1c6831b1c410c5e31f831684cb070c11f85fb0186109c211801f002610943068265165e2cc4165c6ef060e0914690830904690916061807b0846007c14982451a95099600f82cb06723dc403d801f048a099219cc2cb0186108c00f8013046a09dc56d83099ef2031a165c0c30846007c009829b052e0c8411a86a30596026c85e83088643030c2138423084a2ac46868ab50ddd099606184270846109456d8d010dde0a8402c423f88be19020e1c1c304721bac21284631f0245ec728423988be190a0e1c23904a20c8486e823f04ca0b2c0e1801f20e21a42165c01f27cd08fe11f823904a20c8419185fb08c6084c128801f0672486c183423f864208e412883230032030c211838504ca08fc19c8b31094d099611c825106424374103823b06b64c3c061842304be393c15f82cb059a026c47c891f04ca0f547794321847208ec061807b084e108c00f85e90bf20fdc343835d24fe219c3cc835306420a2c16f835705260a6c69043578186108c56882a11a950d4e1ae835706a50d7606184230672472c4854357859a38dc93f890d10ce18bc93a4353928a38dc4844323884e108c0098677283217e211cc019084e004c11c823f064619dc5dc860928310c8e00c860904720c8c1a983f706ad0d4e46c823f11ba18bc19183070186108c59881c321b90c8e061842311b208fc46e862f166200641cd88cd05c3129c1fb423f8bf6006400984630bd21824a0c82128473117c3218f810bf6118c109c1c90c99074e0ac82a500e9072e2d5924a838718fc19141399d960242081c0c308be108c2128ce31992195c6748c670c7a074c72840e98e46194a00cc019084a248c1d980e9125e1a3409c8f811db213e4081884f208a1b542ad89330cde244209cc019124624bc34680e907661af47c0885f1db239a43618139208a1b54499891107961c2a09cc019124624bc346892d01861af443388250b56168411c845f0846106449881390c7a24a431585dd1b1636446c785c10a0e397209cc93101d20ecc49682391f023b643618019124624bc34680c30d7a218440885ab0b7216842c384230272239c3178d851b1636446c78ce90dca4a9c29c839b07321f9c3f8890112321f643c482130e4607440e785fb12660d7411f843c827303a41d98f811db21b0c00c8923125e1a3406186bd10c2204472085a108be004c212801d0c3a0e543728385096e128c49284ef09ce034c19a9092820703a41d98f8103963b62074c92f0d0e1af44308e4110ce209449686870032248c0618013003a12dc33484a3124a03a44988103124e13bc06986a7125218ac2ee40e98d0e030c34f89290bba18b4473401989a23e041d98ed901d213cc49788b300320d7421384250da21c8c71089311232244434483c107161afc1f88861117e1eac06486951201006607484f3116624bc1ae85b9076608e47c08ed90d8601ec00980191266070c03388cf24f6217c734912b11ee1c2c05483c705be2462074c3b304723e0476c80c30846249c17083a90daa24cc488813906a636242b0856501d10d4e2ad83d114c613b443f892f1166218c1b44139876624b47c08ed905c21b5448883a91266319c49381390b1e1624531887f10c60d4c1e884ed125e22cc1b4c35d0d5d0d4e061842319ce364432b83531a910b8649383b31f023b6409c80c300f6108c4988537117e0b841b4858f0b12339c1cec1dd203d0da61d982391f023b6417084230272249c4988537117e0324061807b1b12162c67181dd02c605e448c872d0452436c00342e18e261c9a11cc45f08c6485209cc2390766030c211867f05c213a42d085b90b5616d4279892f124a36346728d87116604e449886891c7e00ec75441398186109c21184250e4a1bbc48c81391ac90b8633f823908c6072c1d48bce84730ecc0618423162e3b6411c8d810b561bb40e542398766030c2118b171db212bc03d846708be118c11c8497124e35fc2c7858919c2360c389880a8473030c21185a10b7216d46c18ce11afe3184061842302ba35840a8837d1931074e231871106d1072e38887268187030c0e981cb0e6208e4303807b08c64ee417043938b1243f21c8c48b1a22110211cc1d303961ca411c860d0c92030c39882e505c10bc65b2848a85c316e42a342398472074c0e58d37018508e60e981cb0d221ca411c81d30186072c39884f700260074069420f841e241a108c0411031072e03d801f0186072c0ee91c70a8d079e3528427003e004c5dc86090459072e17881e703a61c9c213801f084a072c35290648397119c0f381d308be155417880c309ea13ac10887270c7a0b840e5840d0816151a0e5c30703960e4c11483908727119c2138425003a051c71086a911760e6c45c41cb860e01ec2338427084a00741ce8393028e050c71081d70d52240c29b88b1039633ea1c9c307072601ec233846304521674489891503ae14dc2be88c30ac63692170c1d3127908460e9894901860bc40e984f5116e0d7435781d305e2030c27a88b709d624dc0f3893910ce21a439f8211121a032446081cb090108463cc81d301860bc4275893709ea22dc06e835d03ce) (q (ReplayFast.packedGroup 6 0x1f643a48ea5226a30147b3910b0076302c915804f0733097406e8338872f00ec60a8269072b39b466c838d80e20b1c42a42e183c607ec39e82e106c233241c4ccd306f7379c9ba8bf119a10d866ea82590e8e1d143a4922b0f9e1fac32b848b06c233a2170c48705c233241788371987a1f92170c2e10646195c67482f10b120d4e61e8cfc864700ec915940d06450ce69b38a98864732ec2108cc485c333ec6728ccf0cae446c9158a9926423302167cc9300b107ee44283230c3a078c7c0848703f60b3c6038cc9150620843f284850e2a10ec17042cfa06a37541a98c0a83f7078c19181fb180e32dc6648a830c3a3e04243891d10420b443f241fb83c61874191833903c618741b88f8103f64a9c245858706f62a4465d8ce7123a121416782f526510dee7c083890e9a0dea1c4c1e300763e043ec91fd0bf60e243a38051059a4ccc2e785ed20be30121c4c74f06f7083c5148c051826247416841fb8c3a0dc401d87e90fce1fac3a787d90e9247f402885fb04a20b3403881fb18090dc61908c0b06d314c466c4339807633946088ccf041e14c482f903506710d6e107853120be0ce63a68e6d0c6645fa191d0b903c60ce423e803b06b60da466483230fd21f9c3f587cf0fb21d2421791fd226a376c028870d01ba096c70d432380262a0c7c092a7064633421b4c33906b637543a387450e921f3c3ec87eb23fa4a9c2fd92050b9e10bc5828ce686c310bc140842c86bb121417a8e8686b7339466783579baa0d4e3a387450e921f3c3f5842f085a0a042454339802611f47c0920714fa330465d82f10b12330c191c48505ea11a2190c48d24562a64899910b0fce1fac34b85bf0fb21d242ef91351bb620a406e835926c50c6e11d904085ef35cc953426582be3d520f1c1e306363e0c67041e3863633840f182f704ca33b46068cbd110a33c4887874f0fd24a9c91e8cee8637078c606800d05ed078e0f1873d19c1078e0f18cf105ee0afc1328cbd152a2a4c2ec8de70f9a36f401c834d076a0214043825304b631b20f1c2f7057e099465e8a951526187423e8641110a173c67083b500722a64217834d0f9a094c12d8dbd010a021c33681e2862f1c849e1430b802611dc8d184690a3a146c7a58f8709a60c7a17bc265197a332c12c82f719e2195c91642f784ca32f4665825905ee30342988309807239b217bcccb2172338423e8265197a096466f8cd70526405486042f58a421c54170d341059d09961708f6719c209940068c0c85c309946068ccb05c2332c298925f19e10b867b38ce104ca3034298905f0b9e40841328c0d041e1d3c3f4891d152e3e0467692a719de0b4621d82cf9df61bac81242cb8a06079c2804265a40e3a446788f6719c2332c32b8245a45a09449918a988483028c4a8423f890a3eea11cc72105c908d60b1928684670bd417b8732844f0f3406d83f4842706740aa907c841f14c403841e78d4a3c720e4c6e30af1070e07382ae82530d841139092818717e47c084731f0e3d2c260855080f705347e7929880bf007c0a68370803f39e4048401d855241aa00cc37902ce45ac14840138032017c00940198472004e00e80190186109c211801f0026109403d86090c0e2504477893b0c5a2cbc59882cb048901ee00e801908c601ec30183231282235c47781290c5e084c4a141298032180c47780c308462cc425380c308460fdc1078d2080f7030c21184630c1a01ec49e8d85059e2f3a03dc013003e08c47ec80c3084601ec69083090ff101ee7ec801f06123f64009801f0462030c21187f915623f0c009801f04621fe4190838504661a8403d8129278101ee061807b0846340418b88f311e2232c47490b3058e0b4443088df1d9a1eac18588ae820701c43a687d923f9030661e92a71a9100760e181c911ea23cc34481e70186030400e823511da16fc08185dc846b030c2118b3105f20b8400c41e78472072600e82f90d4641142fd84630c99007606080c3084e108c00f84250392079c11a8b2f166200743778fd4846b079c02fc4631f020ee200ec0c10032030c2118c49249a17ec06084230186070c0e4814b00be18346c28b31165e00642138013003a00ec03a87510e92013c07b80d30d4a129c2fc405f8846030c6c2801900f6094402f8bdb007621e403a41e78182070c06188f311c223d434790b31966219c1c28dad104a079c72a88ec83cf006403d801f002600740f3839701a5072600c8013003a031e2a580d48183070c47880c70032182406385fb08c603043268f810391030611a807b003e03048e38730818308d415f80c70c3a070c2fd801900f613dc27890f905be239447988f5119622bc4748bd10476218406087ab040e44841fb88e0846b031c30e81c30bf60064213842308c608d42fc86a518d2193438a823f08ae0e2403d423f98d20064061846708be108c2a78457047e351c6a28d490b1223aa11fc46708be153c06184230cae2f5468d8d8704b22374469853311a108d6063801908c63e048bd84a682071f8c5ff40c7927a08fc00c85fb1f021834634807b00be0ecc00f8013084a118c32687110ca2079438a871f0752031c12082dd04ca040c08984fd09ce0cd411a828684cb421403d423f91e2070e2fd81c3047e09943188244862f030c21182db1a020a6c68642db85422982122c0c30846) (ReplayFast.packedGroup 6 0x18e422c86170c3221dc41688331c821e040d1858909b614ec34b8817096e379c53b453399d213ec89944eb808233541838657223613aa28dc42d09f712bc27bc119154513b63c88209890e02a402a80910412332c6678421187a3342104c209075213b46708cf10393024466b829b0dc6195c27b8cbd0bb2072431c8589108633bc3d48d6889ef335c371829b0cae07fc03089dc89db121c054809109da135466a8ce90cae0a6c1edccd519d21b8c28683da89eb0634154871513f513b604884e9884213bc274911b06a513a602084ed09d113be13e8e11263e0aa42e78fed1b8d13a62868cc509d232e2276c2690cae0a6c275d1171ff632e2274c1570cae1b8c1edc48d0fd21f9c75b883d0a8214fc1408638875333b46728cfb0082195c88d91171ff63302104c487015208246708cd7240e32f41498457240e11f401186430c8201842e7811903ea005c03382511f4608648e88793095e1f542154209890e02a41ed802304123a140a583238026010423e80911f020c8c321864100c2173c0fa83a91522129c67384850d923bbc2908e50894f14342c48f85092b25a43ad4421833a0e4a104c0910a1a11f44dd814b04120a4c191c0910c8a10843f38322884321b482984851985082666a86410412173c2c48c5f085d0fc60098e1103fe4b7c15d91a9088a2a2a1edcce519b611f41ef8cc10526190c32080610b9e07d41d4cddf153210bc163916c87133f4414742e19fc21ef20d3c5070b1214fa062c1a7071203140f1803b07b60b841f882a307510fc617083f11f0630421f8c463254e30f460942e185c20fc42748419981610846f343f189020fc4021910f1ce21d346de87d907663e8489a87150ac6339a1f8cc0b092a379c242841885c30b841f884630916120415a84a7187a0fd2274c2a31ce2161ca0744a78086040c7388ce50bf61624327871519cd12566058de70f9a1f64211448185460a8460443dba17a0f6a233d4210311117e01d85190f86166c22f8e8687b703140d3838907b6078a231c03b083a118a1edc73d07b5118e3f382330fce0ce43ec86b323f9117e0c684d9010a396489a43db87b60b861708ce5151e2a3419c92a7283a339a1edc45f1eae4d2c00d81f500220f6c150803b1bce17643d08de10f9a03dc18083b31e9a08a222fccd51512336c54283391bce4a9c62f44258d724f92170cde70bb20d343e682511b7a501211cc0db10a1069e0d38239071203140f18f8105c230540068ce9084a01c47388f3d0e9a161c07b87d9084f44d422584c709f510965538c15053e0ad42ab8306884716648fe43f78fb63c643ef42e1834e0e2406281e3137a0fdc006888519aa0a7c4f88e7105c21d321fbc1a721be08e40f18c0b07ee173c217842197e210669ba8c1287ef40840d3c389018a078c0d38aa5154233ec19c92a7247a33f20d3c885034d0fd653a8c10834f031411c8389034e078a1f8cc11001a33920d3c04b090e028c0d383f10b9e10bc1edca8f151a339419c83da87e300ec80c9053179e1d14028825126fa0b9a11cd0bd04710f2e2b19134867300ec20e87e90fce1fac6de87d90e92371c7d091fd226a014411e83cd01c2096c3c587b70efe20d42fe85c508b6453428681a284731cf40f180c5071208e467d8339254e0d4a19ccaa500761f9c3f58dbd0fb21d246e38fa123fa44d4028804f047a038412d83ca847308e415f847d0c8619042e7833907a20c5c1edd2a7187a339a18bc01300761f9c3f5905307661d24232864b062e01421e8c03b085e1e843e687d70fa21f643a587eb23fa44d48828050867311f432085cf19ca10bc5f8937519f108e601d910b091a48ac2fd87e70fd6094412d8749009e508c3ec913501ba36f4128833919d211f43218dc707660aa411c43cb954203fc6e38fa10cda1da21c4c389018a3e541e58389018a0afc0f1803b083a012c2438a7714f630140518f7d205e1d3c0378885198a0a949a594071eae32e41bc825103ea02444cc90e287971cf41c443b3807636f43ec8087266a47f21cdc7e71b7a021c11e87eb0e9201440278db106b237d21cbd10b047a48aca1483591f590e261c4839719750e261c483979d2203121c4c389018a00346024389a17a078c0628e91198232ec5b28323a54e30f466141fb81ba08ec88140c583c600ec062832319a60e5c60381fb07120eca0fdc323072e301c06281fb03c632dc1cd90e119910c8e06281e300760c8c32b8269072e30541c6c38d1cd90f0628c90f286c302a46fb432383c64a7c0f1836903f60314191836121c230121b0c1e303f60314850832386c20c8a062c0c503c607ec1e090df19910f06009914b19a240842e783b9a6ea10ba062c1fb21be03140f18dd50e8e1f3c81a81fb072e1de46054397a17a07ea170c0130fb244d46de914b19ce158c77240c583f603141ad8cb6818b078c0fd80c521be1874170835b8bda4082170c03b19760d6c60240c583f642e437d91f5197603142e78a21085d0b3e54c91330d2e41020fdc1e3007607ec17082cf072e301c669873907670a8c66483a99cda50ac0814397a06a0964704922a859f012c24380ab00760e5c6038cb719a60e6c66482cf0be6112c30a899304a218b473642cf891a33647b087eb054a052c3a482ce8737334c5408a7f136d0e5e1cb865722321fa43f387eb0e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c70591a7184d02ee2428dc2803f02ec71d801e8aa31b8c69e44fb9a7a4a5c31092128903113c7e584cf023211746f684479e1613fa1d5c29f26963d5c27d8306803f007c2258e610176007c3cb83ab08ba37b21d5c0c50176007c4428ba7056a27dc2238439099e18142408b9b27820c441d5934a89032e8c0af86e31a7a209c5d244478176007c02b80c516de0a0c223848085d70ae463982ea8903015c00f80c516de120405d44fb86e6005c27d44819e223044602804110b23054227828308723f2c267811925f22ae42e7845d002a12048658ded1d1e420427f85fb0296161c26c85f70fb6110a05dc0bb018a2e6400f848700ae152e05383f28413063415489fa8177152c104848700ae029c00f83f30175153e8688fa087e700a42258797099e10e408c8acb246a11747f28045008e1814069917b03ca0fca2a5c48700ae029c00f80c51f0222143cb8439174e2a9c22e8acb246a0114380860503c914e62bb872e8177195c2988487015625ea009c013017514de009863a8a67004c7ee444580261112123c013048d03ce00980f280f3004c03c40e38026038a111c0130445146e0098e888957004c369449180264442234c0131ddd10660098dd886d3004c234402180260082171cdf304d3161c8404209803e015c062848716de029c227802914523e045658017008a02be78182e2803f031400f80af041209a40218ab9173909a6062801f015e08241348cc90cae0da2134c739054e0a745cc86d9196d0826104826886f709f4053923484130dec0218cd51d22010c02082a50c3a32ec4f88e710e9a1d3c6de87d90fd20a0c7d0843f041206342b18ce50f86339a1bdc0131f020dec01384191522335466482a50cae1dc40a5849102be02dc67292ff0a3e345c0ff91ac8833106432b8059054a0a9a20cccd906d20f6e152805886f7187477e82a7199232ec32b83da84d32e745cd8043054a497c5cc40af80ae007c0628b6f015e3a4420c8c04815f121c30e80a71c12115c4ca401f86f6007c057800d19d102be06280af173a007c13484ab06f513ee1418f570022276a255cf81050612ac3ad940489571d3c54889bd19ca44c489c8090815f0dec006801f86f609a400f8cd319d202bc28d401f86f6015c13480c509f626f400f43f58eda1fa424585870955007e00f8cc90a62339437e8e710b123bec673401f87ea009408c853309161fa43a787cf00de10b40a58875003d14ce243870f0fc913ee5cc8b9d07eb14c4335437b84d2015c60a8057018a26f45b78c0b08ae010461e83f518260e449ba85fb23da10ba134c0c506f609a45ce83df19d109a61bd80c509f63a442998cd304d20a9a299c3df173214c428dd17f1ce2083c824905e89f70dec02b8c15018a015c1ef8b6e89db005c96f43db99b20da414f805886f70dec1ed80c51c762e72275c01322950f6e1bd800d06f6015c0628e3b16dd0dee1bd805707b627b467443db87b613ac27682a71f0230545148e1c89d732dc6028cc5197614c423c901520bd13a60c5905886f7015c27480c506f613ac2768487014e13be22b897489db0a7c1498c0689d72e645ce8b6f05260a9a1bdc37b173513a66028cbb197233040af8f8c87b727b418343a99e823d1a1bdcc0900b23354298917f1ce212bc70b41c98bf6195202bc0571bee0722191cdb91f09072627781c884134a9c6738efb08ae421a0e4c1c900ae2c3410441c98392082402b81831fed0726191820906f6332c6708ced19e214e40e4437b8646082401180571f02121c1d48a83199e3324669837b196e09f427680910a6e122c3f285251d66115c0d88f8e87530c8c10483a909d60f6c048821509d233a432b84fb2426339c24285250e2a4c34759865307ce063415482d689d3146c32b853287b713ac0ab821509d233a432b83da89df015410444d382d63efa191c2090046015c85b420980ae03145cf8df117462e741048b990a9e13bc5d34209973a2e8c1048ba719be0c8a104c0410cae082488b8ffb172d0c8e5cd8dfb0f222e5c048829302ae0c8a18fc4d30bde0c7a02bd0bd00ad08be1178e2b1ae9015e02b808f018a2e7c2a58ba70a9e1cf45ce454f93ea08266f383530411152e02b808f018a2e8c5cf84ef8f2202442108c3d174908269ba8ba4827346248c786ed1c92154202bd0bd090e02a41048057199604e48c18cc8827304e466f8cd3199e13b62108cd106a613bc65b435397e2379a02bc209090e02a466f918306a633846788a971f02446c02b8cbc86a73b2c1d4809109da195c210835289db008c7c0818301021174020848d222e1f9c1548dbd0fb20a341458fa1229245141b9801b040606342fd84d90eca30fc32a86b706950dc619282ab1c5e21da02bc0131c224bf489d82bd00ad082624380a900aa13b424382090f22334c6658cc90a6e0dc424545378fd21f9c3e78dbd1bce371c7fd8cb689db082424380a909da01541d4853719c233c429cc013152e008c7c0911b197a07fc70880bb25be46a229bc5370cae33a428dc5390a35151e6be87e68a732fc49ba8cfc8a6f14cc27544fb8dc61fa43f38eb7107a36f47558fa108b2063427d85892432339a27dc4fb0a7514ce24687e71b7a371c1548e11091a1f9c6de8fa10fb2451407091490d66371c15583cd0fd21f3c41e8eb7042a049429986e31d56) (ReplayFast.packedGroup 6 0x4fc416b46318082195c7518d31091a12147de43ff87fe4eba193c0411d5230f46d240fb803e03ec3188677064e1cf400f8655177601040048b8b056a3b2c5e3882717b219fea1790a92401195602080090caa2e2a193c01f17b6198423b8f8104420c1c0ae867f285e1d6c75b83268cff10645f7467780823fd486c8ea9031a06fc39e8c7521e2347a0dfcd770fce36f46e387d923fa08f435991350fd61d243f48eb71fea064c0ca80411d52163c20e917720ea08cc12d81bf212919be65090f11b2119b63718eb08cd71acc35a843c8cab18d4325cecb178d192639e8bda864f288c2259051064e427c5f7463181f6007c0208ea90e7a18c2322ce591f4118fe242917d1d3d18c661e8d8c8aef1cf46c7435d904e363207dc01f01f6163c6bb87e90fce1f3c6de87d900823aa48e18c631b8e48dc8a49145031a065411e86b30c7618fc6f3866121e22fba07dc01f0aee0afc0208ea906ba03ec24586310bb2379c3228bf117d5191686281c5076918c60208ea901f6122c2468bed0c621d143e68ddb085a10bc07c81c50bb6181e7d08c3927a115de2bb858f1aee1fa43f387cf1b7a1f6430380411d52470c6318dc7246e45248a2818d032a08f4359863b0c7f2ed48788b848c771074827842d0466422419246079aee1f9c3ec8dbd0fd21f3c25385d3085a01047548dc7246e45248a285c18d8208f440088310bf9158607b85608aef0c6c0208ea901f615dc6d291191ab515de245835317e22fb46ae842d085e3754140874486372ecc6838d33062f195c1ee40fb8fd217043e78de717d9015e02b831701f6428c00f885906364e5442c90a30636163c7c084570aee311c2838197285e08443ad875f09b23adc40a856f0c0e18ce25793068c0f1c2428390ab0a76057436e8e7d186915de22b88592146290c14192f9008a0ad42ab45099b7a1f647d08dc7031a0aa41b3c6510bf6110c26c836689ab003c3e2436788ae30fc2ab431b9aee0a0c22b8acf06cd03ee18b80fb003e135418d803b1aee1f9c3f587d90e9247f42fd805104a22d8c754857689ab007c18b8d770fce03ec2c782f100823aa4829848516fd129e5358d7681f711f400f8f812172181c07d8a07026a010423e8cdf0f2210ec5c584d5094e2f6207dc47d0b1e107401d8d770fd21f9c3f58dbd0fb21d248fe91350d6618cc827805101f603e41298c631d52482c11981bf0f6e25a4402850909bd18ce8e1879118e9181e23e8e031aed0c5e02b801f062e428c2df43678fd21f9c3e787d9085e0d9c220431780ae007c18b8b7d0076167218bc2bf003e11f432085cf0c663e0423e86432172181c5eb8317091512ae24284ab0c1118ce30e80411d5229ac24692cb0c6336f43ec8dc7246e45248a2823d220517063f487e70fd61f3c3ec8749085a10bc89a8ddb0bb64ffa2bbd053090a311a2b0c4af154512563af87872439101e985834b022e4e0a02bc057003e3e04243856110b2115c24a8a43188a163c2bb80a7272a1bf477d92eb188e17d40cb85070ebe20542b787090e52101c1fd81231ede3d722bbc01f0ac2216424a8c450b1e30a47c08487186a05740538f39188e21645218457074248d402282852352155a24ac45710b2170424a857719be01622bbc0411f0205742bb8d490c5720642eed0ad0bba42aa2bbcadb0aed1826242917b1bba0da22eec4d925cd12562e0858f08fa21642ee815d1e7212543c88f81193e29a42bbc47d0aed177608c802325c2010466f847d092a323420c8aa3013e12bc85544958b1e143424a92988b833e0442c86071a8e11f466f85dd0b823592303cb2908fa16342bb8d8c8bbb008c97045c19e72363420c8c9d2532063c79a45618ac217a42e0888516ee177460d45e9988a2df46108c2f089617ac6ea87450fb21b7c8fe45df80560dc22eecd771ae637522e0c88518510c6e4428b7680af007c02b8487063616fc6bb87e90f9e10bc05384570b9e163c1d080370c1617ec1c845bf808216767548c3d18b10c6e18d85999aee1fa43f387cf1b7a1f64217842d00823aa46318dc722921e748a2431b863601047548579987a356a18dc45708fa0c6c24685790eb61f6c6e3914905520b2416185fb0c9e190c39089d68af31f3c23e8d3a86bb01047548c3d1a61015e00f85611f02015c2c7820f05e22dca107cd770fd21f3c216820f085d015e5be8a5700ae1d143a487d90fd644d4946848b09b231642c3835c8aef121417a83688ad31b84940456582ba05445c445618056121c1b8c0a9216d0d8e5518f1b06c649b218dc47d1c05083e6bb87e70fb236f40208ea918c6371c8a483712289031601d91fd0636014202bcc2f184237545be401f8ac2007c02b8c0d041e33c42b280c5173e115c1418a971f0201c43a68dbd25f24bac01b8045010e37f49314565854627ca2b0c01f018a2e7c1078057181a21640068ce08aaf121421d86530e361c74298ce51069d083e2b0801f041e03145cf8f1119c2015c6068ccb0a622a5c7c086570aad158600f8057181a332c24380a70a6225ea2abc55719e113a60ff9147231609e47c74469890a11a2107c01f00ae3034665820f0e9a36f424380a7018a2e7c7c0923504fa115c54b8025246a04641d0828527d63f9401b8f6f010e0aa414892b706fe13a229bc45725d6048c77d82f5273a14dc1a74557a042)) (q (ReplayFast.packedGroup 6 0x356a2a3c0410056384476d8f21057a11748298bcf0e8a1f343888dcd13c602dc79543978c3a0e5c18d86570a8d0e5e88d93fd17ad0c6e18d8d1c864f3e7c95341958dc64f54755419382ee02347fb41278b0e4aa2062c03b091a445c54c9133072e1f9c14090fc817f00ac036931500f9023e885922b04b2049a03ec08f003e0c9c02b807d1aee3a4424380a70fce36f491b942f0fb209f42c7914508ae01a44c8896b09e6265c05f898e811f015c03e801f064e081c7b38041090e023c30e800908fe03145b68ea908322dfa062c0410b1e35dc7fa8ea90fd21f9c0c981950f9e36f43ec8dc7226a47f411e86b50c762fe420c8c46811f010406291c31d522db45bf808f08310316020858f1aee3aa43f3940b0189129e23f8418864f015c03e80410b3a007a173d30d05be209a047c45d1f7a35da03ec07d094e007a03ec01f064e00b47c0807d04fa15c404782e71bf20ae422e917b0af3115c7c7457180823aa42a386570af1151e020940c80fb3a4424380a9005a4c447908fbf00fa05ac22e8229179d0c9e00f84a7064d132629293f6894f151c6bb42e784fa023c1734327a40e0c9a24ac4b3264d08be13b822e8903317442c8b7e818b031462341718c962e2a093d22b04760b3a07cc4a30a7e1a4c3f940c589161fac3a487e70fb21fa43e78171085a10bc25980c480ff1c243274057803e015c24a80f9003e015c24a807f024e3e0c62393951d5110462d585c90cea13248e94127803e015c24a807f08be491c28c84850b2e3a7c30e8f8116ee115c7598e87261a3bec27283d7024d0cae23984808397115c0e541278e02421a07cc07f13da129a03fcf8100fe03e42c68127223618c20e2c41109ca0ada093ca3118461c5477d83c1090a1bdc37684e326821a1207cc48b0fd21f9c3e787d91bce010475490fd228a308c0c684d90a3212142cb857c80ff14b47c085710656161c2c685c10a32121474f812722aa10bc21687450b9e176c07c807f08ae4c343e183c107ae13941a7407f80fe2e0207cc58d20ea071407c86068b83090c62e432b9f020cac2b8c2431849150e7c18c1a894f3e0c6244495a17a015a240c51906d1090e37d85ab0486408439385e11c161c447248d62887f44cc2468a9905021f9a195c0411d5243f4245839103261fa43f387cf1b7a1f64216842f092a371a0dfc48b209e1fa43f380f70f9e1f642169135095e4d6a0b8c03b09160e443f487e70f9e1f64216842f087e1a5c3fb407f8b2e1bec8f482430e4e12ec195902080af007c2b8805700fe05c42ee81bf094e3e043448543247a007c2538b330d220ad40df85c10902007c2538b330d2206fc15a85c10506163c04f82a10dc605744f285cf0bee1f6c0d845c1808200245bf867f0b811a4661a867f188d150e15a804100122fe45b68a250506150c600867f0f362fda344c01f00ae01fc0b885710bba06fc25380410d12007c02084a70d22121c05381bf0d2a0fcc34ccb7316fe195c7514695803e01042538691090e029c0df852507e6163c5b9863522ba2dd43f383791b7a0982348c48708fe30a420c86571d46311a344c487014e007c0048bf907e62db22eec04100122fcc2ee8c17056a2ccc60c867f104e308a2eec04100122fcc2c786570c6a45747518c190fce308c1bc8dbd0a4a09822e0cb6d24122dd22dfc379244d15c600f805700fe16fa240d42f0eba1f740d8417180ae01fc00f8c5b0b3231240b88c33003e309462d81bf1702113c52e80411f0212046018b33060e05742a18c5d0a9717741084543856a468c227823f0e360c9680883248903010494c875d0fba1202192c4850ca2194c300871d024613fc2b8850285db046405b816d1d1d0b5e21c843b25120e047c34171803e316c61281bf02e22e02130cfa11b8e06341549226841f0a3414782bd05761a520d8c283159e12020b8c487057e152a07dc5a1210101fe2e0820f003e06c407d82d700fe16641308ecb05da19fc150815d0dc6163c192828302e10c966a48525104e0aa46e3875f1d664c343c3923285db38e402c4261803e01040048e39190505c604782ec80ff0104004858f009635dc87e8ea90fd21f9c0c68eb70fb245143448691011e0a0c0b8807f0a860c9440084570f3209844b54691a1e23422344ce3918e10b5e020801f0b1e195c31a915d1d461f9c6de8fa11b8e063415485990d120b5c7658af70832115c3488f81051a0a2c1bf82030d2b048c9f5469180ee0a2c00d8ea68d13007c2c7915d0fce36f46e382a90082195c7518009104e327a343c4e5187d05c6047817085db25fc4bc872505d9129e2ec84a68cdf4654823420f841e170602a80fa841f007c0d880fb041e166471c8d4a82e305c47fb4495a28a174c2e0420f803e083c2c78687194219dc0ae8f390cde063424a8fa08d0f01042c780232532063c76f875b0ebe02b475b878702324bb490e84af24aa0c1a33bcecb060d19561be8f86836303ec00f805503610b5e765809e83630c9c0d882d70c6238e46a346318082379c75487cd1b7a1f647d08dc7246e45248a28195047a36c43ff879e85af38e468341b18082195c7518631052e446c6c681b11d9632740c7930d07ce0b5a0d8c6312236010432b8ea31b1a2ca414b82bf1f0219542928457261a3bec75986c5210e06c438046559aca0fb464e818f05af) (q (ReplayFast.packedGroup 6 0x87e02b8657091a1f9c3ec914509b2047c22b8fb883330a5c40b87b7060a175c12b821e81c30ecc0708199177622145e241998332038427d8bb320d20a543a68dbd0fb23e8473880bb228a158c5f544fb833203841d984fb00824a9c2ac9069052a1d4405d874917de22142aa4559987a2ed227dc7e90e9e41a45db88851759066607083b31f0202fc5c080bf16ee17ac23a89eb09f50386020841d033215640a5806f21363e447b0907d0e9a1d44359823b1b7a1f641198749010e44d402783cd058e0384635455983320ecc24380bf014a15643698d5d110a351a369d0351a66221468e46c980e21afe16390288ab30104875801f0d7e1564953848b0b0e4aa43a7913100de1a540af874500b2013c20691f08ab343ac020841d0fd21f9c3f584630e9e36f411987491556156235fd0eb003e010419c86650d7a122c2c392a90e9e44c40388695059a4f7235ec7e90fd61d3c3a48071059a0142332d2a70b121f9c7388dbd0586021a19cd22b091a33643f382c122d1066605f8057037a066460b8c2f146628d419c85e9a54e30f46184199876602fc0cc85e918b5066605f8057037a066435e8c1a8333010420e943504b2118c3a3874521c64a9c6de87d90d2a021c8fe91350332324415585c503ee17f4332933b10651af67c080bf184a28c423a85eb09f740cc4f786f523461a1425e84328767010435e814b07661afc3648bc11752443c3a6874f1b7a1fa404384fb0552209c5e146c98d7a0ecc35f81e1853a195c24380bf03c11b0e80885028d7f121c05f80a516e6195c5b98b71052e25ea1d9c14b00821afc037909b1f22502483e874d0e9e09442fd87d907661fa48a2848b0e2a158ca118d488d7f015c26286be8d7b121c05f80a50d7a1b045d68b7717762f5c887874f1be6161c2c4817182e22f62360c6bf270201c49f98e710e9e049e093801e8d7f02fc60d93fd18511af624380bf0d7a131400f8f8100fa1afc5e08ba902b6090615182408d7f010414e86571d464acc5d98a1d17d6443c3cb843908761d3483f84611f0e36f43518b9083f31f64020841d0abe158c0cf878d03f2110a35ec6b9037a01f487593f328120a8c68346b9898a007a35ac40d26191ac623d9421010115565ec8fc51a3d13062aa84c124751abe38384150da24e92355c0650ec23b447dc81ad272d05c6020875b0fb605c2354c5070b123c3490946a782ca024c6da46a38702098234acdbd0fb2068a348c339254d0e26242838906d11a261b6934a8cff163c00f461b82fa3f1a0fcc617201107de6de87d91b8e452415585c50bfa20bc30d419b808210746f387cd1b7a1f643998fa11b8e45240fc81f70336039a325d2a703473e846e39149228a0f3411e80e103461ffc3bf4649883a379c3e68dbd0fb21e347d08dc72292185c0cd863b847a039e6d880e70bf918c63e687d923fa00ec3eb874b00a208ec027913501ba288488145dd8eb61f6c941432380820c8a05fc0bf212217722f0ce07003d177605f847b030a177405f818508f63b6c2f04607807610749ba91bf218e10bc6de861f221917862f080be8bbb3b6c2ee45e188f600ac0c485c08bbb01b402b45c18de215de6b885479cee4d3a27acbf126ea2f0a1ecc2b5269608a43274399890e0dc6015831b9d0a05dc1b84313805638440ff82bd05764b7c1a58445187d030618990c2817f01b403e80bf1fc611740468177005604447c090530fce122c2c3917b179e07cc1ec845700c902fe036807d1ade01b403e817700563a1405f80c100da01f40bb831b073230f45f792a708420e4c3f38b95031a38141ddc46520a50e660bb81bd00560e5c24592a70b0e0e646af8115144210b425784fd25e2033a1ccc1bd072e122c2c380411f0205dc0158bf10c7e10b421785cf05021d146e69177016a0944306887326190e5e3f487e708c61f3c6de87d9085a10bc6e3914909660eea18dc0bf00820304036807d02ee00ac5f68d5d14420c6c216842f091612bc14085870e8a013c6e680f7017202d461e903c817f01b403e817700563a1405f80c10c920304036807d037a1cf46a583971a4237542318745254e502c6c8439781824a746de87e7254e30f46c840bf817e03042bb431b8fce1fac6de87491b8e37541548e111a650306036807d032601b403e81771fd2030211ccfb9261a104c41384e5235105c67d084f51b8d030618d806d00fa05dc39e817101822eec61e8bc308420e4c9ba8b87031a379c7028ba908c23b6a060c04100da01f40bb81bd083a030461e82390b124a9c1c9839123b21f9c0d080db0d6608cc1cd423980822bbc2a38d091bce17643e687a1069a36f43ec83591f42371c8a48e3d047103060de80c10fce118c6de929d1a0105c6020802b083a195c24691170fd21f9c15482ab0f9e36f43ec9149228a17ec359839702e2446c70889f9160a2ed4210848909b62e1433c811525ea231a0b8c83d1d6e195c020802b160a2f642c48f8502e22e2c08a93c703290e5e32b848d0fce1f648a485fb1b7a1fa441e8eb70082445c15481bd00564ff41cb8e11160a347c2c48f8518ea045476588c7073234322cec4850b461c549868a650afe3a2a2b8d22127a50e662578194872f12343f387d9226a442c3f587491bb60e64915431b80da01f40bb873d0c3a0e5c5e08d470a8e0c6c6f3835326ea) (ReplayFast.packedGroup 6 0x2dc351430588ae16e408f87612302136425484430bf6184c30582850b9e394425086eb03ea009439880f30802393212bc3a308f228642e041f98b1205120f0c45725d61c2438b856b02464c120a2c50708ae047c2dc8fb90ec21364257856b0a761c2436e8726815f07840578f11065207e40a282571a9213ac6a542579f02115c78880bf090e095c05382431a420a544ba4257828a3e0478882431a4236441f49068828b3e04788855b060a352c0a2801f20fe0e8c64141459e222b6c22b80bf023e16b41f9903900e21d346de8fa1031a4f2c28f81691c1e05149108256860b3e04788835d003e50bc3ad874f20d20c121aecf8108ae3c4408f85ad101a090c0208d2120d21d346de8fa11f0a06341ae8ca083f30ca40f080af1e2207e41f78d011a92443c28c84d78e9a36f42a743ef865202bc0f08f11270202fc243865707de1206053897a87df0ca40fc80af03c20fbc834874d1b7a3e84218c18d1ae10fbe7888d1f1d4a0fa61f7874c83f30ca405781e11e224e0422b855b03f23e0456d8d01221e1d346de8fa1285e06349e5801f0a3e05a470781452442047c2d68257a4b6392a0fccf110082107432b8ea3003e16b421890690eaa1d346f987a71b7a1f6411980871f423e1415582ad031a158c22186b303f2095c16c83e707d2392c0b48181191910c632b8ea3003e047c2ad84571e223a943a68dbd1f0a032c3b08fb918ea12ec42d84e6865302bc0f0832900ad0fce23c85ad0e0a060481d863c87df12140208dbd0fb2021c7d082a9031a19447858f6886bb147c0b48e0f028a488426a837f0e010ca62d6845724950b8e37f84d683c3121c05f80a5015e0b8c0f08f811f062eec19482431a950ca602093810d824fcc0a5801f20fa02ec0b493ca83c33e0c0f08f81065240d41218bda86533e047c1830584863482171c0af00ae121c05f80e1814a0ca2057c0af060a03841718d471a3a41a43a68dbd0082021c15483ef1b1e0d7422b8dbd1f421f645928b2900823e14a178c9d003e175c08f83f30ac6110c7dc87610bf612a4728860a87e736f4a17801f023e115c7d087d9164a2ca4020807f1f721d842b384a90886394436f43efa0d21d346de8041010e0aa43aa87a7052a37cc1ae85870cae36f47d0818d0082021c15682ab16462c9c2438f8503f21eec64e8257023e0b649d183e91ac90b8e42c82e31aba341c887874d1b7a3e840c68041010e0aa43ec8aed1f020fbc2c28d5a87df0104a1783ee85c7216402083f3086241a43a68dbd010e0aa417188271b4910c61f980bf090e2b346988ac908610fce05f804107e641a43a68dbd0fb2021ca1782a907df0fbc00f43f38ab6216456b8d33159a2b2432b8ea30902007a057c0af060a038427d83f31a0235242428adb1f0201043698d4b0daa14243a646d5a262439c2f08c828a6f121417a85368da70104887865f9fa61d322c2c4850e2a3ae432783b30bf63a0c2c243258ca6194438d85ff06490fbe22785b9023e20341f744fb815e0c1407080410a0e16241f98d010426320c27d865f1a951a8e83187768cbf01fc3a689f100de01640a5885680ff115c020807e89f7115c680804109f5170e26c91a30bae404435143f3817e0fca27dd10f0e9a01fe6de8087055201fa1f9c48707e61314053407f808236f43ec87e1285e01fc27d801e815f038418285c3015e197c834874d1b7a010404382a9104e41a43a68dbd0082021c15487530f0e1f6414a84571f0202fc2438b2d0da6007c053907f0b1e056c9598c9f0592074407b806927d60a14148c29106fe3dbc1d0465f81c20c142e180af0cbe3e0468f8d21156a1b5400f907f18ea149429bc4850b42209c92085368dab2ad422b8f810ab1197e14e86572566007c0208457023e197c834874d1be636f43ec8587010e203415486d3823e115c3b08fb90952136422185fb0c9e0cbc582860b0e2e1c441428b2b09ce079c7b780ed004a3cca32fc4571562347c55a8558815f197c7c08859017e121c05782a91b8e1d6c3a7906915aa34d4218c43907e6178c21880a6815f010405f84870da6007c053858f02b63e04227802910b21b54834874d0ea643d46de8787010e0b240e880f71f9a4fac022882716d602ba36ac8271a691b4e7c08041023e113c42c85b9101a156469a90690e9a1f641f746a3889e483c82391ef1f0d197e14e865725661ae22ebc5290d450fbe7dc876109b212a422185fb0c9e182c582871107de3e1a2e1c30503ee16246f94305817e015c18284c51851156608f935e860b015c07080bf060a311452a8a5710b22b5c8d1855918b210c6242844f0052010408f85a30b861b0c230871b093215ec0c681ad143e13647d0875d0a061f7421890768ab302fc42c8c5b0cae295c52a80410ab6120608f91a3089e00a442c85b91f721d8425484e7099a404419a83410e22458c39382510dde39bc6d382d4860b0384182805703ee3e0405f8481188e156408f84850e2a175a240c04b090212149868715023e175e20984010ca619349ce824c896f1f6c409807e83ef1624283804109160c9c3f487e71d6e36f43ec80872292451415581f70b8a136c32f86c70bfa14ec4168e41096d08260208dbd0fb2021c1048fa08ab34c34623455585763a2a27dc4d9232101fe221856b0bf601fa1d9c4610a423e1c716430581c2)))) (q (q (ReplayFast.packedGroup 6 0x5e4188412b817e3d645be8385034e06c40958b7e83633d644f5861d0b46086a0d3c14b02ae3a345b6412b817e3d645be85070b120ad43718385008218740d388071d6e36f443684b716da1364a0d85b90bae383427c40ef80fe02ec02b80bf1eb239845bb40bb80fe003407780bb077e01fa05dc07f017603bc1ba8f83075604ac2258f8110b234cc56a907f07fe31fc0d884cf0232420427f857305ad0eae7c184031f020eac0ad858f20fe38ec4ff8b85087210ec2e785ef0bc61a141be82b117550eae0208bb30756074c55c8d1287570a0c225874d0fb20eaa201cf8320de2ed4698815b0b1e41fc63e843905da173c158809e87ff056c19443ab865e133c08c844686eb0efc71d8bac865301042a540ef8d7203ba0d8cbb510b234d2095c885176d03be00f80bb00fe0afc5578ab3025634740778d1f03622eb47be874f2262381c63a41b1864a007a077c0ef01762acc557807f1eb22eb49f092a6825702ec03f801f025634845598aaf156a0afc7c08f59175a16b47be874f00de052c581412b81de02ec03f8a8708120dd463a81b11a3e0c940958bac864b3d6403f41b1808210747c290c71b7a188c88640ef81762acc557807f057e40bc7ac8bac817701fc05d80ef077e1ae2077c0bb089601fc02080ef03620a8c14f8325003e41fc194815b0b1e439c83e874d0ea606340cb8dbd0f0e371c15483ab110a0c1c5ca8bef0a4a16fa1d5cf8110b20a0c014830728260b941f383f90806074407b916286530a8c7c084fb10b22da41d543259eb213ec4428f5908963e040208a23060e0c945f785a313fa2e54898874d1b7a371c154828d0516183c1b9820326b90c96511821315a506c605d807f01de0ca419288850b1e056c038874d1b7a50bc83f8dc7055201fc0d8882717de2e4c599809f0dc6394c42041b180e21d343ec81b0864b01c43a68dbd285e41fc7d0818d1f020c9450e8b9105ae2faa192c0710e9a36f47d0818d1b8e0aa47c083ff192e0c921ffc28300e21d346de942f20fe1f647c0804119622d84a1185fb0b86110a194c6b90175086e2258f81082a506c9d283ff0d5e19cc38986a10d3e1b0c0868dee82571214a1c93c0817703bc03f82bf01760efc00f821b0256118c953841506520f7612893c08653426c6e981550d2a1d12095c29f05460efc00f8d8f1ace359205dc07f01de0ca405d829f1f02010415a934b1eae04ac1b68203140e2f1c59992b71716055483f821305c2007c5ec818d0812044c2d1817903d904ae1418f5908ae504c00f90e70e9a36f46e382a9025502ee038874f0fd202ec6bb801e86533e045948bd71eb2007c83f8c9d07ba363c28489f100de35940a5802502320ca2284cf59003e2ca47c080410e9a36f43ec942f1b8e3e846c682a9031a0d9e242836687bb3d6400f845700821874887874d1b7a1f64a178d8d0b420f7227dc88517d902e605c879708c212b2192c48508960c9221ec2831e26209c98682df1f1d0fa629981b8843f0a0c15a812b85164d2c172801700220f4c4ed40ef825601fc077829f05463e0400f83bf20fe0fa421e847924b2087c57b8c8d05060ad47ab828d002e00441bf89da887b0a8c59883ab17b50fa623990df1e22131c2258307172a10d400789e081df27b47c180710e9a1f64095801f00fe01041df80ef08ae16ac1eec28313ca0cbc2e485fb0d4a3ed422140bb9eb239c405d8070843f26f45e3412b80fe43dc7c1807f057e04ac077821b05460a7c17183068437010420e80711e7a39b43a6825b04a636f43ec82331b8e3e848a483cd01b61acc7b5412b80fe0a0c09582a3053e29c4183412b80fe01c43a68dbd1b8e0aa480940ef97b60a8c8878e7101771d346de87d901763e848a2856317b102be7c082830052504c5c1407f817e02bc03f80ef00ae04ac61780bf087a2dcc5b285e881ff1dac07f412b817e305c4f680bf1866379c9ba8bf1186103be03f80af01de04ac7c683f51a0e43ac0af83dd003d04ae07780af00fe107468582a71f1a087c54c848d226604ac31387e90436341a10fc62d085e30f49ba8d0882572aa47c68041083a2a6424691170c4e1fa43f382a908b636f43be8fa1025631c2077c0af00fe03bc153829f043e01621eecd6700b10d5e03887510fa210bc2e7874d0fb24cbc815421fa3d61bf42e792c5179610ba077c0af0e7201fc05f82a701de087c00f843d178a0fdc8899031200245141548fa10fd61364904818d0916322c2b1852f1abe3da46ae421f8e72166483f8d5d23ce322a03fc0af017e0fa41ab821f00fe2dc45b28a21187a10bc61185cf254e4084610407f817e0f7461080bf187a308c95385890a0e01fc3f343dd817e28b4121421f86ae0fa405780bf184a195c10f83dd16e1087e05f821f18490d5e05783e909f614247c08057017e121c0528357187a2dfc12185b916fa10841c98b6d031a058c77a4509a23602fc1ab8b8089f702bc1f48057087b047c2dc906d192a46021f7c5fb0c0210f4089935687d302bc1f783e909f60a64a0480bf1f363e3416782c31b8e1d6c6de87cf0fce10bc24585cf0a6a2b5c8f58d1289f70a9c05743ef815e0fbc27d83f58df60fd227dd40900820a9c7cd8545095e30f43e38d3509d73aa400f42cf891a1f9c6de87d91b8e452415582ce87df02bc1f4c295054d0d762ae878c8653) (ReplayFast.packedGroup 6 0x1014187836a81373e0403e800b017e07dc0d38d4b1b1e2cc418880e3013601d43a68dbd1b8e0aa441380671b2250bc00f431182be056c0aa8307003e07cc650417382be05540b9809e83ef01f40d382cf1aba07dc178d0eb003d0b3e03e800b04fa009c10382a7059e0b0c6e393cd0eb5086e95c800a83ef01f47c6800b1aba14bc0af8c8b00b207ce08892e28217320c971805881eb1bb47ad408f8bda002a03ec07d043607cc07a808f001602fc020810b1d52311c74880bf011e01047548a5b037a3e040058487014e30c432b8317091a445c34c87e705520a34013827d1b7a4a64600837f0af107ce077807c838b209c0e2930c837f46c4146410b9d52317207ac19b00fb023c0de807c81c70c5401881ff1e4239d47088a9d06e646a42228f6f14be038c07980f481f31dd475b8c910c320544976850d259e03e2073c55f0aba039a047c08f01af3a44005408f817e042c04780d701de30c206bc0bf011e035c00f810b0b5a07dc6148a371f02002c243937500ce2dcc052842d0c0e0bc42578bf5025643ec0b4874508ba154c6ed8bcf01ee1c840f940d78216023c05f819b1865023e1a981f7017e0c94624810b003e0dd45c08a21011e10bc2e7845f037e317409587451bb645dc07b82c701ae0c421bac0bf064a29747c0801f00ce002a192c19b021507de10d810a839316249f1410b817e0c940e4810b185e3114510842f0b9e0c5c00580bf18b6384480c9053179e1d14366937c8217072405f8325003e042c7c08a3718522d94953859d1861042e0e483250082002c08586572819042e7c080bf021631241cb92a7187a3172085c00b003e02fc2f68e1120320aa415d82bd20a645ec6e381130fce1d7495387dd0622042a0e4c0bf001610a401a891d203617cc2258583086e12f4266837503ee072462d4375817e3e0451b868508ba1c445e741f788ba002c48e81f70393195c0e441f7817e3e040fb8a5d0d0a317438d8bce864b007c00580bf064a295c52a806716f90c96005801f017e0c941a98f81146e019c5b9435b808a0c9e22b811f064d0d4e32b8041281a002a192cf81017e007c005832514ba2e04033c02704fa047c22b8067008a0c9e8368fb90ab24e5a192c00b017e17b41ef901920a61f9c9538c3d16fd072622e80410016123488b87e705521f6474b91491c420722188c03b23fa44d42fd84d90c1a44741288f968603133c9b44227804e0fc210dd0e1001506c67b3800a834f0f7c00541a3801609dc2f68e110552371c306875d0bf61f748fe419b86b6002a096c5b9003d042e61e8c4681df1f0c1e0818d09b2039e9e88fa0818b1d6c3ed87e926c102ee23a84188163101c278810a80ff418c86780ce80af02c47d0400b8176015c03f8161017e02ec0058a2b145e03bc01d807f057e308c0628c21254e16241c983910342067c1cd40c581ce02fc00580bb18464dd421684af1462015c2d680c5184a11e40d8919f0b81031603f80bf0176002c07380ef18464dd421785cf085a12bc5158a2f14620afc02b8f81083a181c0628bf30c3e05a428f9221082a4e940df87171b521774306845b07de157c32240e7817e002c05d8c2301de01fc15f812d18424a9c19387e71b7a1f646e38fa123fa068411e85c501cd04b605f800b0176150a035c5eb08ea112c21b8011086613346d784ab2065002e00580bb00ae058403f400b81de00ec05d8057037a01fc15f80bf034e002c035812d18b2439421f83d10c62105421682810e8a0f74028412d8176015c0de80ef034e002c05f807f057e01ac87b8c5c80d7002c6f387cd1b7a1f647d081a30c9204b40cd400b807610749ba842f001636f43ec82330256371c7d091fd091606840cf86b3047a1fac3a4805110ee096c80b400ba6ea10bc2168697007610743a287e71bb6014424592a704b6082c2ee806b0015069e05d8057017e069c10d84c5188d086e077807f0176015c0de821b089600ec7c080bf044e122c953812b14ae1d1420a941b274a013c02886d101ee09443b08fd716cd089e01d81bd057e10743f387eb1b7a1f64119812b0e92371c7d091fd23b2014420a85b9044e277a10dc0bf148228f43488c44834f02ec05f81a71f06311a0d3c0bb00ae02fc0d384791f02437c52183f30b8206c67c085ad08f205a43da41a78176015c2d680ef007601fc05f841505c6506c8da86dd036204ac0d387451892013c26391c0836316b401d80bf23b2122c07b87e71b7a1f6421381b0834f02ec02b85ad01de00ec0958745009e03dc0d384c72375069e077803b02561d140288253009e03dc03f80bb00ae10542d680bf148228f461a82a103621d743ee81a7060241820d8cfa11f0a06349b98bf8834f0944095883b23fa44d42fd84d909b6158c30693311f42173c2fc84af0eb618dc2de86190bfa20b4415881710be49ec34e412b9b7a1f641e58fa081df02ec02b807f017e03bc7ac8b7081df03bc05d805700fe04ac05f81a703622e044f58f811ace506c37a86eb1c0e10ec6f2806083630d4c0d3c0bf16fe069c5c090f716fa4a9c1c984210fce06345b683bb1e49069e9ba8de6825702ec192805681df01fc05d805701de02fc7ac8e4316ed03be05d805700fe02fc077844b1eb22dda077c0ef00fe02ec02b80bf1eb22ddc0958b7500fe02fc05d80571eb227ac7c082b50c1e)) (q (ReplayFast.packedGroup 6 0x36f41808305008a0a9e153845702320d4a182c311084a41a43a68301004a4be4128851b0fb20a540208304863702dc0b19058862341a43a68dbd054d0c0622b811920d21d346de806d014e4fac14582a78552371a10cc04f1aaa0a9c629802b0636013c9038d2b19be001c149847d1fc633cc3c89205135632ac2e781f5002e4a643ad878f20860862153c04f1aaa0a9c69585ed1c2244ec1548007053241aa153c04f054e40d45f242a78082013c5a88b4f044e34ac14a906920d61d341548dbd0fb23e840c682a71b3e06743678cab19e6035e90481110b72035a153cb4f16a2089c695829520d60aa4020836685031b7459b854084bf17b42f58d1a8497359c00341a98832168c0d4848508c212643e5857d250a1c6c2718530847b08f432085270a52394211ec167225d08c61bc820e845714dc62a4223997e3e2469641fba262439c04841c3809e141465f41b19b7a414c7d081a788ca40fa0d1c19d05c1066e020804f0bea4a646564173844e34120b8c18f05c103be0cb921c81bb0a2c32081f51e89035e01280b702c64164066835f03d90316922877706fa14942688675063214ac05b816d01a902fe05b802081371a24099408f9b9610ba027c1b1009d01f608a8300806b02dc7c08035062a03bc9cf85e7225101e6152829d00b1013e03e800b011e031403c9409009e01bc03882a5017e122c4b3801f1d220b8c02c404f80fa031403c94090076002c103841d0e9a1d443a787d90e921fa489a91fd00a2013c24583590476037412f8795105638542fe86690c2e0d7426f407980f201f4062808f00163e0406b806f00e202fc04d814b091a122c5988967003e049c6a5827705c60c1c0ff910902a632840188d17016e10541188ec30ae2088c12582e4824f0b341618dd30eb2371a06bc03b0016081c20e874d0ea21d3c6de87d904661d243f48dc70cd6014424682c71ef9026e047807d018a01bc0a580bf0916259c04d40bf80fa01c401d800b040e10743f387eb1b7a1f6411987490cd63dea04dc8d5003d01e603e807900860314a04808f0136127c00f82e307b60d5a04dc07d00865024005874f0f9e01c421782a50b9e44ec02c407980fa003403e8f8d0296031404d80bf090e029403c87e9093e049c2454079818a07ec03e8f8d02963e04047800b0f9e035c2178af10b9e05c418381ff02b2054c00f8c8b006202dc115851f06fe488411880791f3105c603e87cf1f1a052c4f1800a81af1f3c21785cf2042023a062c0d7013603145dd8487017e0294020808f00fa05cc5e3817117b6195c0cd848f1d4a1d346de8dc71f420aa40c681a3003e032c4138bd91f0a158c5c5899b02d248849778e0e83473a8c3e18bd883370314047809b00fa1fa43f3874f1b7a2b1c7d09349171505ce04d80c51776066c020808f001605cc5ed86571c220aa499b82d483370314047809b00fa002c14c829d178e2f6c0b9c5ed25a505c60cd808e818b01f4062800d011e026c153817102e62f1431684f5085d05ce0b8807d054e026c0058f9b28120a6416184af060e47fc3e38b9520f6007a0b8c07d0016081c246913315321f9c34b8dbd0fb2371c7d09149079a08f482088772812070a062c1a7011f01f4005817102e6023c0628d8f1d220e42062c171034605c40b9808f008201f42438d4706721af42458c3d1b1a03143dd874f1ace01c414c8d64811f07ec03e808f001a002c1038aeb1aba2ba44db41fb808201f419c8a211f361af4153842f09160b3414093dc811f01f40478f8d0296010400580312032220c82982510e8a1f344df417382e201f400590eb0622052c0aa817319261d143a48dbd0fb21fac325417380fa05c4188815f03f643ac00f804102e62bd45798589254e47643f393590fd50c4603e806f1ec20c4435f909a83f701f48758041083a3e342978325072636f43ec82331b8e19ac0fd87af07721a520fdc07d21d6002c103836b06420b0c0fd4171813601f40b88bd7001a01f47c6814b0136002c5e08e11055241ac6e382990eb638a45e6417181360e5c00581711d222eea0b8c00b00fa026c1cb837507362f6c32b829d00ea1d3c3f4915d2426161c0b8437582be05540ad8bc717160dd400f439b872e026c03e800b1c220aa46e3875b0e9e01d414c846f178d0e5e03e8f8d072636f46e382a91c22002a1c9c7cd20f10c4603e803b0016081c037874d0ea21d3c3ec87490fd244d48fe8051009e4a9c11d835901ba097c3ca882b1c2a44020fdc07d0622002c10390eb064214d42c4842d0f9a1f5c3ec874b226a47f46e981fb1bb50e46a048d4686eb0454971436b904201f2192d17f0a6a39c2188c07d00de1d343a787e90ea21d248268a012585026e0058e910135042e87481d28137002c7b3800b04fa0c9404d807d062204441b5814b06ea0a9c085887d1a8d042e0af815502150dd6152933d00b10dae192807d1f1a2b6c18882cf00150d4e8368fb9097e209c273432580fa502404d4317862a05e48b94311801602fc243837a861f11cc20c421b82be01620d3c3f500f9026e06b800b1ece026a077c37d2022478a04dc09b0436069c00580ef003e2cc4167cf8100cd03be0208ea901de364210dc09b1f02002c013807d034e3e341678af104360c1c0a981ff1c22322c96f8013235107de13e802708ae047c4379163008e) (q (ReplayFast.packedGroup 6 0x14dc6274235853e0a5402c422b8cce328a082c031062a05e40829170844f0ae41fe82e883931fa475b81c8816305e401280b0835306ac343417382ae399a03fd1570479007603f8cdf00fe00743c8813480ff007474881a9009e089c0d4804f02e6303c00e807f137a314c115815116662ff2115c58b032e141c02085f50ebe20542b787090eb625a422e8bce8353007403f8b3302e601fc4de81a903f61d346de940b04473e84081804f033633d20d4c04f19e641fc65541739ace01fe0b989ed035222140278007188601fc6078223044f30f462a42238082013c629815d149a0ca40cb85f5042242ac22b875b0eba136c2598b7b1d6e1f7486290e3254215a4220407f809e294c00e8f81056a0a2c9a5801b002208141c08163022a01fa0f4c28308ae504c10f41a993da013c0d4804103d2007210cccf30bea367a0f4c007057e3e0415a8425043e028ca0382e906ca29b441381e9053e088c69541e992f625bc4be868f06a23ec20d4c885009e001c00e81a902be00346c341a9803a013c0d4800d1a3506a600e804f000e0a7c8de874d01ba117482940dd856a212406e4173826a00720b8c04102e104d615a83d9269608a47dd9265203207547d9401d826a481c00e804f02e604d448e8a4f14a60b420b9c04f003a04d462a817313da08642f681a923d6001a0d4cc0f0b1606a461641c382ae2ff20b9c135003a013c018901b022a310c0b988c7095e10b40d887cc82e7013c0e1801d18aa04d408a81e9000e05cc5bd821900762ff40ab91dd0345070e00e804f026a293c529817b099616b47c5903682e700740278a4f14a6089c09ac173263204d42ef8173803a013c60f8c2d026a2dec6ea874502e6502c62a4173809e307c5bd8c2d04b2070c0278b7b183e37543a281b102e5070e9068c0e826b27b409a804f003a30b466f8007043211f47f18ccd02ba3e0422b8329042e355a09ac1c3093a04d20ecc48506d214840ec4135838604d421d81d8842f12148bd853683b312148bd847d1f02085a09ac1c313da11f47f1804f043249bc08c845719be0edc00381d916aa2d646568cf52532063c3af87871e62161c09a84bf0a05076623e8fe302063e843ad8eb7023211f466f92051356190c00b86dd25f204a476391d0838700744f682190386013c5278a5300ca08d40ec822a846b046422b80b7004a0df40b69063019e12fc72892ab0d090766607858b000e06a60ae8f3880cb115c0d48d67016e04640128163118e12fc22b9059066a0ccc1a784e700ca3944280852903b23c920e1c04f0386303c5fe845702a2013c5278a53065208aa0e1cd670385085e2348e510c81070e0278a4f14a614dc0278bfd000e055c22b8a4f14a60104088850d004a31540ce886d06460b8440380ad20da0c9c7dc84af09a20cd41a092790a82416418e8065071e0e2c0ee89cc82e7013c60f8b7b17fa09648f04103832e1eb2074cc791f0a34b206cc6b3042e1284181901710ed007600e89ed02e50076027801d01b2333408184790922355c5df803b01d226f4003829f0d9d040e00e804f01b233345df88851a8a2b8c573821902b6439c961904d0e9a1d443a984b109661f643a48de91ba6040c6ab92a1252e408c8fe410384a2173c7c0860d0bfe0b4206cc1bd009e00745df8ae515c603644de800701d20a7c12f89f081d311e4027801d1ffa341206cc04f003a2efc4428d45043203a468281bd01b20a7c12540d987ee00ec20e807120561d4412d87490fa2376c217820b0e6e036425a40e9806206f401d804f15ca2b8c08a81e9000e057c03792c3209a1d343a884af0ee61f643a487d1118e374c6ed850b190e0d64331401d803a27b410c401d809e2214074801d046a040c5d88ba10082070a081c04f0c3a0a9c0ff85ed2492040c00342a7809e32fc0ad92c32136413424a8f90846b013c5ea8d1b19c600ec0e1c23521cd0076074804f022a070c5d881e9000e384414c801c8387221407481150386013c30e82a70552040c003817903d22b146e3875b0e9e44c463c9137158208f2081c15f05324174961902b2656040a153c1bd110a04540e1812f00da02940278e1115860a9c14c81270516001c4ca8985040622f4160828712d90a9e038825fa0563cf47d3874c8387013c5ea825f1a3600ec0e1800702be01bc11ac74d1b7a39120f4c5ed03870c5c00d924881d3070c08a806d014a013c834874d1b7a40d40208dc71f420aa40c6940b17ce084c5c781631e4a07ac0f4846501d1070e834874d1b7a013c81a8ba10082371c7c482a9104e2f9a0b9c04f03862b9c7c08173009e070c5738f81004a0864103823513e244c400380c5190d08d60e1804f15ce3e0410c874d1b7a371c15482a706b6013c6de8fa1031a010422b8119004a20dca058d570426321c11a837906350a9e0e1804f08ae2b9c7c0821900da333405383ff1cae355c022855683870c040128219009e04641888015002e00dc02281c3054e0a640038179062e46ac8648ac523520a2a153c0710e9a36f415341c380da013c053837b246a32fc49a81c31f122c24696431188ae0464180802500da086402783a125f620dc0538f81158a01041888299000e031463c913104261d34a058d2c8623013c020802500e241ac3a682a9281634b41098c7924120c6a182cce30bea3622180d0690e9a) (ReplayFast.packedGroup 6 0x147407a40af889e02ba087c10f2739079e35d81e68017081c00541d5875a0752135c4cb2755098e05b8702823b00c408e4225858a098a079c2990f4903263468590817b1acc33c4061854e447200ec29f0dd61bd417a801d123a17b47c0830104f609ac0ff8e1100c2484480c917b0d0a46a418180bd044a11140798143019212b2181c01d0bda00c48e74301803a17b495842f7858e260a0ddc53303750bd6237801c85d30ba40af815717f50ba661b8c8f02aa35b2168c01f19d50ae62008413023e458a10dcc2b0436353a153c0f309cd0a7e8fa801c8527040c673818f193d0a463f2858d2625003e00792f281a313440684147816e46cc0a341c38386001a140c3e507c2194a12bc6a11c4d070e9f681c318a5019601c91770eb2021a00ec01d19be019211acecb193104d611a8d5080cb04d403241c983924a9a032c01d00ca0dc211acadf15ba07646a14135846a04d2121c0391d5108d63c8801c83b307a40ec42179be23f1c0b280a880d7163c992401d803a01ac691806b00ca00745ee82171a9a096462582950611085e035801d189622140068d7e80ff25c41c3897280d727b4032801d00d62ebc035801d1a4a01ac00e807f1839078e0b1812480ff01ac00e8abb156e078c681807f1a4e082e01c8f890b12122c33291d90fce3e9c916407f956e2aec87581c1003e1ad403f41e380d6007400688851a3104be08a9140824b105490b409782ae21b2035c065003a01ac09290690ea21d2404b943517bd025e00e8065012e41a43a887492869025e834874f0fd21d346de8f81141e4a9c5f08485104e0bd415480971d6504967c08a4b189a2de412c812517f607a48718c4f031a121417a8eb2824b078c62084750832313c05dc2f7286901ae032801d041601ac6a78885001a3602035c065003a082c05d806b025e00345de8adf190a09248ef913080d7019400e820b0176049400e8f81042e01ac89881550a1a1d4c6f48243046a44c2121cd83050240ca035cc9900d6329a10bcf8117c201ac5e94125803a049410b800d1a9d085e2c48243091639c480087ea824b007410b801d0249090e7f38b8c824b4a9c3f4874f2262221464c40bb803a02ec092800d1a9e354487585e0841f381c5f04125825e049400e800d177a353c56f81d881bb2ccc5e440bb803a03741078d4301763542107c01d110a2f4c1078d83047b01c411ac74d1b7a3b8206ec01d01ba22146a140dd803a085c06e8885003e08c65e9821f80723e2210bc8851b01037600e888517a6083c038874d1b7a3b940c68f2508c20372107c29f16663582105cc2b189a2de44428c4103c62fec8e1801f03d2058462741e9833a162486a41e39492291409281d9189e149470381e321a23fd20ecc41b0072162495390d50fd21fac0cf81a10f9e1d24216842f22ee12c412d8253041635aa0e8c7850f061dd46de915281df000483e40bf804a02fa032c06501de07a485e847d03b200748518d4d03a2337c00341d19b2633ac6ca858b032e057490e87850f063adc3f081d083d3007459a8243003a312c6758d9302b6439c3a687e10ea637a40e88b39166a14da0e8cd9319d636540cb8dbb0ada12bc98440ef81de008c851847d00ca007c7c0801d042e07446818d27032e16340f4808905523a14146864302960db41d886dd1a1e0fb477b87850f0e1efc3f683a50586123a0f4cf810ebe1e1c66f82431a1e487469241d19f02090c077847d00ca3e0410b864300463a140a590a3003a337c00f86dd03d2083c6cc809f0b1e07440c78791194d083e0cb858d03a235b4950880710da1e4464741e99aa2353c950880710da1e4464241d185260fb477b87850f061efc6de83a5047a0222077c01d00ca007c7c081d1157a307422b81e9014e03bc4de8231041e349463b836d04ad03be6818abd1f0201fc68780710ea61e1c12185371a4a349c2c780ee83a300747c08457043e07a405381d1042e08d212bd0e71cbe2be211ac01f1f02007411a829524ba11748bd8231036a25640c78197194d08d65708d51046242bc64241d19f02007c10b8f8103d2090c11a80710ea61e1c7c0825703a235b46cc8159054d074603887530f0e1d343b98dbd0eaa1e9c2c7815b256621940e8809f032e12e404441d188ae0fb490e81d1032e03dc5a28ca700d24fac128828505a60aa41484257846a01c43a787e91aa24a9c6a7421f88ae007400f8f811496087c05382b9137a08c46268bfb02a214dc12b42b9803a292c7c08c37048614dc00f8c4d02ba095a153c1970b1a3bda12bcc4d08ae007c627862b049700dc72b42499a9e470c6424065a01a019211ec2a91dcd03b61548097831a0222032c25700c901fe11a8d030532343a032c01d1eb221640328d7f003a312c6918d4d052a4a948364065803a3d647c0823d00ca2af46818d25012e44c49278c7700fe343a04bcabd1f0214dc12f8d2680cb00747ac8d67047a3e0411a8249167e01c43a6811f08ae3ee41938537066a03b46cc802500ca416404b8ca4849308f411a80710ea637a408f84571f0241b42dc8fb9095e20341938537066a011407690570496097c1248ca70a1a150401283a10dba0e74066425f8ea637a43a687e103f1092e22b811f1f0216e44068064847b359c6268a4b1f0230dc0328bfb02ae08f4286858910da201c846853c847b))))) (q (q (q (ReplayFast.packedGroup 6 0x366028807f053a01c43a687510fa2006406c81f9053a01c43a98de90e9a1f840a2829d00e21d346de8fa104571f642b1914483f3348c580826d0455036614e850703f20cd400385b901b107e614e80710a0e1d4c6f4858701b2001c0af86e3211a150206cc40d1e423bac17d806680a3006401d807f1b0e310c14e8d7f0082014482d830480a3310c6bf80410a0e0a7458d80511a3641a43aa874d0ea61e4c3e08dbd0fb207e46f48dc71f42001c15482ad0556067c0af86e304ca0a34145856306da07d422183a5058a03620fccdbd04da371c7d0831b1935014658e8b2100cd006603f801903f22dec6298c4b15fe307c0ff835900a2303c0cb920d10124ce2028caff183e314c283803906ba1d143e688071bb6014421680f704a212bc18b803125fa231c0e1853e86bb00e46de8f8503622ff21accb7b189600e409587450f9a014421782510b9e3dfa0fcc01903f20a745f283571b2507e600c807f053a01c420d8757103a1d443e880a5085e187c4bd4019807601fc6c38bd51afe07e4621829d00e21d3428387531bd236f46e38fa104da0aa40c68c9b0032001c095826483f3310c5ea821f19c507865ea92a319c5018e3a687530f1a37a4312929280770d64788835900aa0d6403f803b00c60d7422780291f02013c6cd8c51169634a42c48507272641a43a687530fc237a40fc801f02b60c8495084af0dba10d4907845d03c24bac329864d0e520f543028123014e01a20fcc7e1009e07e46cd435d889e425c257835d003e013c6cd92cd18a10d76227827d0be6044478b86f886b3018c01d83592142013c6288be321c234a42638e95089616ac28185cf0ecd0d6639e835886b7013c6cd435980c601fc01d804f1b3631445f184c506a3087c00f40638e7a018a138d37104e20652031c03b0cae01fc1a884c500c6013c1ac8c1d052e12021acc01f0cae00a405381971d46258c01b81ff1b9e00821a9c04f1e2231321a8c03b00fe1314031804f0cae007c5bc8341a3261f9c19ccdbd2545018e01d84c500fe007c2c68df280771cf4031807f0672131401d8f1100fe018c19c84c50076365c62b8cf71b42113c1ff403b98ae33dc697829517d2096401d8f831b4100ee2258d9700760c8487384af0eaa1d443c98749009a03dc27f92f1006610e406985cf18dd0ce6870806318ae131467b807f1b42365c2c5815b20fe4b3479c8caf095e478c183433582be37ac13243338b960a9a192c19710110c86283815b0b16453a0a3c381028d018e39e806286370aa40c6801880c7131403143178dba1b8c80f840d000d048619a812121990c2e01d844b0b721d8427c80f709b20134a15844280c73d9c03182d50156112c4ba406380aa018a0f2c6510502388a031c11908d610e422780a700d21814267844f0052018c02293eb086a13fc22e86bb054e1a0c0f2813085ab0a5c14e8c1e84c31b8c04f407f84c20c2c03f4273881a0c6a130c07f04e60b54130831700fe0c84027865717c2360c01c90bf222e3fec6934321809e008c0468f75023e115c023804516862d1435542d584c20c5c03f804f252a00bc23b865716862d145f080391d5e112c7808d271b660a5c12c82d505521c44327860513a50c6e377901e862f01fc185831b062e0c7e0e5836086370c5c03f801f009e36646ce86350cae027c3e98ecb194d0c5e03f82610617013c6a8426180fe0984139c04f1b39098603f804f2812313a03fcda300fe3624130831704e605fc23d8f151aae3d9418d8be684e7368c6ab8c55053a09cc14e80710ea21f44185431da11a2c0218bc261062e0d840e58260862f355c6d18c55053a3154038874d1b7a3654a0b822284c3355c6c48da31b3e098418b831d17ce365457f831e863b2d645aa835b1ee90c5e6ab8d891b3e09846d18317063a0c7e6968be708362d4c5ab8d95253a1d6c3ae87cf0e921f74285842f085a45dc8fe845b0baa12c430c9280863b36245f38d571b460c6e57f8d94862f367c6d18d95063634b494e875b0eba1f7418e829b062e001a18ec27d1b2a010467a8d9f13ca0cbc08c85cf0bf64cfc221809f09b21b8c0ae91810b0e17da18dcd9519ea368c103829708ae046418d809f0dc60fb40ae8285195a49bc111818f0eb607440e78eb70b0e3cdc2a04285804605ac05b905920c60a142e4431b99ea3b2c0c18cad036a05440c789ac84c336246d18d5718aa0a7475287510fa20984139830b96b22d548368067095e2c04696426198aa36246ab8da3053a0984139cbe706ae3652130c0a716b22d540cdc3a1246a005c0228f030e0101fe7c1807e819705fc2d9831f08e6468c18580cb09823e2a03fc73d00fd052623b80a91bfd01fe262819b014e355c67a809f07da367c62a815b1b460a7492b87550f821b8c1d2836d074e2d645aa83a912fe01fc05b86731e524efc0a485ef0d42118477f419b9b3e31546ab8cf51b460a7492b874d1b7a066c5f3826104e634b2130c74d04b21e5c21c84610b9e49142508f491959066e5aa8029089e36546e3819b05520de413084610cde10da18bcb5916aa038a188c0a713390c260278bbc8607013c6a1430185323cb403842f7a2b201c217ac96505ea3a4c17b42f5931a0b144c241a5834a3c920b8c15102e10a7e29183b284f710641c4405f80da017a12bc6b704ad02e626780b881eb) (ReplayFast.packedGroup 6 0x1b2c08c845709fe12bc215853b0bb6174c43840d799ee315c7c4808f8082365a02ec07f00320174047876f1ff603f45f4408f9a5e03645f482591b2e438c0ce8caf005605dc074405d80fe006402e8c57011e2fa40528039042632bc5f48d9701ae049c364902a81af058c4aa815f022a4b8c183408f96be0b3a02ec01918ae34bc047805d17d1023e81a8d9680bb006403f8d9718ae34bc834874d04da32bc6de8fa101ae371a00cc03b00ba023c00c8097809e360200cc08f00ba00ec00c8097009e195c00f86350fa608d46b04097812e01fc02e808f0076006407c865724261f9c6de804f075e2f4a07cc657011a22940d8409780fe0174047803b0032025c027801f01f218d46b0409780ba01fc32b92130fd61d243f38dbd0fde1e9c027808f0076006404b8bd31a3200e48df8ee5052e09640268c99031a0b6407b81652445025e011808d243e023432b92130fd220f475b87e7009e16246b086e3012e06544d48c99095e0d8a047c05d00fe023c091812d0cae013c6769193032e1f9c0ddcdbd1ff60222096c123011e017400c812d0cae013c1228bde825b013c04693870cae25ec14d8d6c8247048c02e807f0cae023c20d8019025a02a40d8c4891f7e25ec0a586290d5104b602e807f02460064047865724261f9c6de804f0b12384415480870b7600e40968ecb171904b65e4829b0b722762091c05d00fe0064047876f0cae007ca128ea2811f0174047911b009e3492047c08f00ba01fc00c865724261fa43e7804f22362ebc0f49429085a158463b408f80ba01fc01d8019025a195c00f8635009e023c07cc01f1d9606d402786570fa6065c63b8297138d023e22b87d302320a14647405d80ba00ec0478d87003201fc07c812319c602a410c412380fe00ec00c805d011e03e45ea8039163a2c846bf8e1105520af415d8f21010e1d743ee8113226a136488e8113123a048c25f827280a3140c028850081f3361c0d880f91afd06c66bf8bd51a36096401c8fc521c61d148c381b11935023e047805d17ca00640dd8be51a562bfc6c942199f7e060c0b5800702062022047c05d011e02a403f80190432384415480fd17420c949888006843302a420d8219043a141c9518325032e1d6c003845b1d9606d44b1862312b1087665f8aff05a108665d88ba1052e0c940cb80071d9606d44ac41f98072025c0ab87450f9a0c8c0fac0ad1b9903a601c81b1016e2bf2047c08f00ba00647ed80e903773fec07ec03901f903a650b81ff005a16e40dd800702fa10347658e11274a0f8c07441bb942e0e1470882bd05763c840898123923a16e40bb80c109a212fc7108e6f0e4d03f60438065268a1d6a074c2bb03764e42047c05d0032023c003807f1d9603a45d88d2318f200e48df8dbd024503a676590bf17ba2e3c0208fef1f09023e03f801900ba03a4283841b01fa2ec46918039024636f43c68dc70c3e0b1c04740fd81fa42fc5ee40fd95fe379c3e6809703622e3a074c0e917ba42fc69140e9808203f45d881231b7a06c407441238e8a1f346ed842d01ee12bc0158177223a4bc46e640fd8dc60a6c98b405d803200ec03f805d01b235fc6c380f9883a338c2c58507163e010410883250bea001c3ad8ecb08b6326c30b80f880bb006402e8d930082036410c875d0fba03f46958041169e2d4413e832f0bf6110c26c831281fb01047f7821880bb006403f805d01b20b440cb8325000e03f46918b39166a038a07ec2d1052e3b2c65181b501f9017603f8019007604b4091805c828b046499f41238a0e01040918007204e05142c58197042217d426c875f102a15bc1b781711d9639d470881b514de30fc8d441459536038a091c023064a2a6c7c083f081fb05440c189ac80bb07e40118145000e017414d86e3064a2a6c7c08cbf0bb2115c97582650b0e03f4338828d02463d4416240fd809626944f289a31f46261c859886902321cfc07e894a828b0104283841b08ae05142c582110bea13643ad8eb708b61884319853a828b0e1420d8cbf1d960a5c2ec81b50206088c04889c90eb63244659878f0c42270410e89cb03ea4f9a02ec0410046001c14d832515363e0465f845725d609942c381450ce20a3402e8123210e0b1638b8726851b140428182cb09520cca0a2c45713ca182c02e85fb0a02140c26c84af028a110a132c457197e176400386e302320a141db82230bee1d6a0fcc41b03f2141c76581b50206088c4e3875b052e3adc22d8cbf18f218a40a892a083f3001c14d845704ca32fc2ec81f884cb057419441f988ae001c3718639107636f41118119050905168028b00825b006406cc08d004616e408f845720da46049f5805189520a9a00cc0510032195c03f80a5009e50245bc8c4d0b1200e4754812d133903160278c4080a3006403f94090cae013c626858924261fa43f38eb70fc2115c0a2801f014e092c751401980fe006402880d918a6141c625804114a6293c0fc8c0f0b16065c2fa88090eb61d7c0038775102a15bc1b7802515f203145fe41f9989607e45298a4f00cd07e660f81f90f9a0c720fcc0411b7a3e146e38fa117fa035e154818d01ad036614e8051003201c43a687511b7a1f4406c8b51169e364c020821900ce41b49c28d2a81b3014400c807f01b20dec0fc87391a4507e614e80a700821b3c7c08a9b0335)) (q (ReplayFast.packedGroup 6 0x30b45df80a5007201741718d5480bb084c6438167025d013600c803b00fe30b41718d551a9a01041098c870b72047c9d1818d1f421d6c3a7910f03e6341201dc01900fe00ec02e804d009e30ac03c801f0b1a39c2026c04d00ba013c1818c2b00f211cc02785b315c2131c74a90e1089603d43b085ef0bc6030c0ed897480bb01346a2805d199a3c445df8c2d00f2016403983390e9901767888bbf1a9a30b403c80710ea21d243a687d9098e0c2a026c04d00ba020c045c04f1855020e02e8059010613146a3405d898a351201dc01900fe00ec053805d009e30ac03c804f0116332c8bc86ce811701e4277405d985a333403c90071a9900ee01d801900fe01740278c2b009e016404580ab02d20252055c0a500f201c43a7804f0b664aa45de408b809e01640458095811e3212045c1690a3e48842d9811f20da460425d84e680bb01fc00c8c2d00f200ec2d9805900e2023c3a78c8702d201745df80a525510176616807900e21d443e8874d0b6603f402e403b803201fc01d804d809a01646aa8c2d199a141c03c858b0669020e03c805b8a0e162419a403b80fe006401d804d809e016410d8c2b0aa2353a01dc0591aaa30b428386e302be01e403a874d0ea636f43b98de90a8212bc01d8c8702e60674099800106da369c045403b80b2057c5718ae5037a4b4402d8bbe803300ec02680d7003203a404183610032020c04a82e302fe11ec76d8576810701fc01d804d01d205ec04186570246195c055829d12f5065600f81591ac1048e605834116ed020e00c82e301d202940bd80190246029432b808301c105ee074804d003200ec03f8bd518860a74038874d1b7a078477291bf10f6063464d82a91c1e006c14541759ac2023c64c412d825a3a6a047d1db0e9a2b1a026c0e902ea0134047804f00fe2f8c01c84ea82eb006485e8019009a023c074804f17c62d1c5a48c51144210b425787c7060e0a640e0412d9b9e2782047c019217a023a073c1030109023e026808f0cae006403f85ab0622163400f408f81ce029404780190106048e2d9817b0996045470984fd03d6100493c40e7811e048c00c408f809a195c00c808f014a0b8c070d18512f5023e1d182e30cae46142188547138d013600c807f009a023c18f8cf718ae42bc65780e71a5e03ac070800681d7147c0ba81272575038614c80e081cf315c14a80e1a00e365a047c07f009a0064047847b02fe038476d82e30b810386026801900fe023c04ac5b31d91023e62b808f195e025469780e10532254c18340e1833a01c40dd874c812b0674834874d1b7a0252047cc5701c24aec0c6808f23fe0c1a047c08f1ec5038662b8d2f20d21d346de92bb031a02567d08d96809b013407480a9003201fc04a80e108f637e2070c07f009a03a4054841b01d606d4081896301c20a743118b7b1b922ff2070c41b01ce03848578b7b00724a8c863875b0c3e3faa075c07f00320134074809501d64aea093cd1705e64b8a075c1ff0a3e00c40b78d1707d102560548df701520b5404a81b502062562073cbfd05ee2e3a070cba105ee303a04ac2d5015203840cb80e71d36025407589e0812b06e4632833f0129039e00383ed12e63ca44ac40e185aa2e84607934905ed02561f082f4809b0064026817f08f63b6c04a4049867a0cec024851a812b0064026807f012a05fc23d85b3217e2b045628d23027216f455f8ac3007217fc07087cd0fae36f43ec874b1dca371c22091770342067c15585fd04ba405a070c42f0b9e173204ac019009a05fc23d85b301d201fc50b8a13027216f45d88a11142a106c5ee80411bce1f543e687931b7a1f640438085228a452415582ad033e159c26d85fd0f1a20b441a86190331013603f801901d2029407085b30a5a01345bd8a4d14a2312c0bd81bd08364aa43e7842f0ba2175404a861f08b6144428780e70e86267c42f868a812b26742ca89a6809b0b8c003829b040e16cc038874d0ea236f48ed8749024e0bdc01c835710f606340268169194501360f781eb01ee043404a804d058e269c79f8988824f16cc50b8a13171e05a428f9221161624748d48139245e11741bf8e24824716cc07ec027023e21bc22b801700a103a60e5801880bb16cc171811f20da460400384af0976476c58084e718f205a49aa40198076006402e80d79b1602ee0278d8480bb006402e806786b6368202ec01900fe017403380bb009e162400f819721aa2f8a05dc06700fe017400c80bb009e007c0748197009e16243f480d7242503a608c84570b123adc3ba80e9095e4664976815d0cee32a2074c19709fe2a8c26c8ca91032000490140d78eb61e14044921d05920c1c0e78ecb02a232a205dc0a7009e007c6288f89006e0e82033c07f00ba006403380d7017600b40278be3254e07a401c8a210fd632a43a481651d75035e027807f18a22d1c5a4820b17c502ee0278d2901762f8a033c0d900ba00647c080d7009e2d2c03340d7803201fc02e804f18a234a412f906880bb006403f805d19ee162c0cb80e901ae3fec044875f0f0e48741839311030603f40168b0681fb060c6cb831502324b8c8b98caf015a054419140e980fe006402e8cf71a5e03a45f480f984b24832074ccf71a5e365c0cb858b16ba2d6c283841b04223e8426c84db0eb61d7c75b87cf08b61e1c40a921d0ade) (q (ReplayFast.packedGroup 6 0x13c6c2910f02cd00d606280831f023e0c243810d009e00746cd8b3f003e068403781d3221e2c3c6b680351a490686027874d1b7a21ec95182a9104e3662062c083018a3e0c07e419985460a9468740838332020c184419981060c0c39e8083090e013c6158039003a06640d08c850cbe44c20d0c5251c0e007c0ad819fa1a249aa0ccc04f026704cc6a8419382ba055c04841338ab602e206ec48700c102e62438022810704cc05c8083009e03745c6819323062f220c9c50d090e00745f1934b198e0db400f867f15f21dec33640dd890e00745f18a0d141211dc3538221003e2f24026841917c1020e06e804f16f2020c2c4819e81072e342868487003a2f8c0bd8bc9033e067413680830325037602780dd0cfe162410740dd890e00740598199003e03740cfd23d17c103765f18a0d1412013406e4199890e00745f18e0717c2141c0bd80dc80fb01f45e440b3809e2de2002c0b30009020e07088070105064e90987e90fce1d3c136910f16663a445c2405b854a016a0bfc7091f7502e609984c5017104362dc84151dd6112c9d287170e2205fc2f182cb021a044c6d48601284505fe20a93a50e221c5c22585b91dd6500c305810d0bfe280a0bdc2a5066902e639e8f810172007c243801d0072013c0bd821f21ce056c3a6907d1b7a06340c7887b0552109465482d71b3905ee243801d02e7013c62840b98e7a3e0400f90eb1f56013c5258bfb0172313c0e284c8817310e45248a451496400c02684d9186e02e432a41659d2230720afc01d169641446ce4133826604e2002c507000904ce243801d017604cc0b9809302ce013c0af81651ac21b8c150934b1fd2089c700897e82e705cc00f8133009e3eac91e8c99009e360c58a8b19009a3b2c6b04173809e121c00e8d8482cf3a440a9416582fa3fa20afc1651fd104ce09980c482a7013c68c4133826604e60278bd2826b4a8c43d93f11b0504ce0278e91090e346400e8d85221e1d343a78dbd0fd221ec1548827254e360a093c127283d04be4dc807712e504ae37181238bb22c0409187d508b245d2091d1431601047e14c829b18ad04461e983d7251103f60278c4c81eb36dc22c833481db0a6414e830681d33b04183829d186d03668d48e10812b064c08f80610b4e02547c08025035210ec22b880d01b21bac728834f0e3210049d240c3890a1c543e180ed0ca50256061806101d20252077ca651d1503a60278f8103522b8419340c380c2030c2d1908081c305540778eac8187030c03081110b4e05e420681ed035a06ac77582ff015607dc38084570b91030e0618111012a03a4070830681d3030c04a80e9009e314414c84ee81d3025408880c301c3195c2e380e0818701840d485a71c0e121431f80c3037e3b7417f8554812b064c04a40d988ae407c16287010571025600e809481a304449124095812a01842428715104e299415e80d10f863b5c06c40d1969e034206cc1ab0b4618fc7458f1e81a3168c31f87151dba104c2bf834a812b14b404a40c383ba3b7204ac0610b464204030847f012902ae18c80d0812b02540bc82ff090a0da40d485a30c7e209c8d484050a72392a04ac4690b46047c7c0827b040a18242688fb6811b14342838ca680ff01fc6b28153193901fe0af902c80c3007401140538ffa01d2011c019004600f66ac803b809e354a011c07f003200ec011803d00a501762c680c31781014e029801f0b1a013c6a7819721aa072c5de4053863e3552026c58b00a500f6011804d003e01fc2c480c30046013403f803b0032007c2c4804f15ba2b7c0cb805300b23b2c0da8c8502a200242528001007a2d040c187f51365014e0cb850724020574403880f1b7a1f8400287890bea48dc044856f0c32073c01f912b079e0faa026c0230076006403f8ccd1a9a065c2c585071f421d6c3af8eb7102a48042b7800706de3b2c0b88c86804700ec00c807f00a60134011804f2142353a011c04d00460c2402792a70fce36f48df82171909014e029807f003200ec026806100ba013c1718d4e80bb0134181806102fa013402e92a71c521fa202ec05d009901860268061011a013ca0a8d4e811b018402c86e3009a00b402781c9177a12bc0f48115118e3212030c04d060601840278d0280c3016415085d91bce1f346de804f177a2b7456f803921823b94043825304b606840cf8f6a80bb013c5de81351a05014e06c803a809b1cf406c804d1a8a2efc01c805d0e8a1f346f3842d1a0a12bc029405d9b7a3e149a6404d80b203642dc8bbf007235145738f811a9a01346aa847b02fe04e42de805d1b7a1f647d08dc70882068431d405d8d0235343a287cd1bb6379c21680f71a0a12bc016820100c1013628386e302ee00ac0fc8115190e2a8c25791fb085a04ac3e64023811a008c2dc811f089a4fac028403b80320134045805d00fe013401d8019012a02aa061c19721a902ae02780ab13aa353a055c04f06a22ef204ac05d009a01fc01d8019014e007c027845713aa353c1258f8880e71ebc7b6405d8b72017401d840d014a01ca02ec07f003200ec026808b05c60172041c62f25ad01760278d4f0b7203f412f910f1a050136026807f003200ec05389d5199a30b46aa858b02b6141c873900b0e9a42bc0028c870c4205b44aa404d803200ec03f804d00b901ce08a922480bb) (ReplayFast.packedGroup 6 0x3a943a68dbd1dc200b630e80188043021c00a8035009e024c6c28021009e3e04243815f0ab60062010c015006a013c0498d85005a17cc0278c51227600e402780e9071a0082016c093002a00d40278c51272601c43a68dbd057e121c43d82a9104e008a010c0ed19b1005601682bf0126121c01180211d7a00b415f8093090e008c05a802d009e008400a8b791d4a1d346de80c2805b016c02e802108ce0054010805b005a013c0328be1024a2de4857812d17190196010801500ba013c28c8485001a01ac5bc402d824a007a010c015012e019406e802d01b602d432b848d0fd21dd4027848701660afc05480151e4238440ff8fbf06da0aa40a59117006e0004010900f02762e3206ec0db016a446c0278015175d036e02d805d016602d400a8b33003e3a446bb91c30fd213845c240cf890a1c5498682390ca60f5453281128167049402780b50cae019400a911b091a1fa43e78a0f175e38440bb8115057a0aec85880c080cb0194059804f016a00545ef804f002a2de433f8df280cb02cc02780b5002a017402d801f16f2025c33f815b21ea0194205930d17c102ce06780b3057e0372067c4850166013c05a86570852121c049847f002a2de420c930d0d6a06fc1f38bc905520c0205ac015010f024c08640658836056c87385071a7a456c3a640158126121c00a82bf016a02a40438df7090e0afc0118065009e314432b848d0fce36f4772818d0f85021e2438015057e024c05a80230072021c2468fd30fcd021e0278657010e0b1c8bb87490fd6033a043c039009e021c6de87e7019f196424540b5802a024c00c801500ca288421684af0072024c24382bf009e168c05a8d41014a033c32b911b222e50a424682a901ee1f9c6de8ee5031a07ac60e816903023a5c114827e819f288421684af1a8205cc032c03900ca0e5205ac5a3002a2884216842f0072024c24382bf016a195c88d9409222e17449169429091a0aa4155825d01ee1f9c3f88dbd1dca063406d848501de033a07fce111a4903be07f8f22819f024c2438015057e013c21480a508fe30740f881eb06d204f474b40b5837a288421684af009e2d1c5a48d9b23be381c08a8ca9226231440bb802b019e02d42428b4b1f021c54077930c81ff03dc0de84af083645840bb80cf015a1cec39a80fe80d711ec1b44019857e121c00c406580ca123491687e705820a22032c2c3059a019202dc05b217a02ca02dc05b00d604940b2807281cb0b9c4ba4073805602dc0b5808108c243bc68b8c7b037203947ef853280b7005404b806b024a005401a804f179210a4243801d08fe106400f805b13d2279c5bf804d1701016e243801d009e043402d8be080d7005409281650126064c330807300d6103c0d086e3239214fa0d0cb9b23862e22039cba317222fac03987e72519064e0c98bcd1746053c5c84193832615945cd41759d2215da0b2d23d00b9049602e8d6f0167017400a8035001a02ca041c2a1262d01ce4368bea80bb0c2400ac015090e024c011805d1d7a00542438093004601740398f81078212a428c859b090a3a7c77d8549247d01ce02e8015012601cc02783c10f8603c438a859b01064b7437f8ef8810730ac6a9801f00f24fca039c015090e024c02e80831d7a008a02ec07300ba005401a80930172007c0d0804f049101ce092801500e602e2092c05d1f02381c08a81770056121438a8efb261a1ad40ea84010826209c3268f2122de0932039c0150732017600a8083024a01746188243180d017600a8083024a00d40398ccf00ba356a039c487052200748758e7119a629fc540807319a1049600a8083006a049400a808a824b10a424382f1003a11fc20c812480bf017c03740838106024e243801c8107005402780b91856354c56f8add03821ad403c4015810642f401a800d0126005401c84eb026b013c6274015810643dc0498083006a3e040b9804f0072313c0b28bfb0a3e05a49108a4b082a4e9438b8da9002a063409a8ee4802b05a428f85ad028607b400a824f022505967c281358eb604d47f54093806a003404980830a32299c0b94093806a3a4401c804f0086106c60e85d91bce0d341da87cd04a6096c6de82331dca021c06d83cd055e1e7c524878a8107024c041803502ca35bc01c804f090e00740ba801f1d5236720bac04f090e00740d0801f238632a20b2c0350126020c7488d6f0072013c0ba801f02ca3aa46934175809e068400f91c302ca31da049c083006a013c243801d1b363a440498174834343c40c68e7b1dca03dc3ad8647154505d6027801f1a4a05962ec8de7076a1f343e88dbd0fd64fba049c04f090e00740498d1502ee05946cd804f1bce34920b2c7d10f9e1fac9ec92a8810700d40068082826b17640b24083806a020c09a803501fa121c00e8173009e10a4243801d08fe007c7d5816188322fea09ac03502c2020e07e804f1492291462781d902c900d601a8303006a020c243801d248e02e2041c0350106013c6a741259912017c667818f24d500d601a8139010600d47c18096821b013c5f14097809e2f7a01ac083006a1cf485e8096818b063c84190a6806b03140278083006a049400f810d0e9a36f409a4125809e3604027810d0e9a36f4772818d0ea21d24243801d1b0a41d407b812502c20b8c0b4816782ea360a086c487003a)))) (q (q (ReplayFast.packedGroup 6 0xc5ac41318006196a096c0030b2504960018be88227000c697410d8006365a085c0031b4503fe0018cf681fb000c6a240f580063552079c00318a503be0018d9e81db000c62a40e5800633d206ec00317cd036e0018bd4819f000c6bf40cb8006361a061c0031b1102ee0018ce28173000c58e40b580062c82059c003199902c60018cf2815f000c64d4097800632ba049c00318f1022e0018cac8113000c655408780062e3a042c003194501f60018c8680ef000c6ca406b80062f72032c0031a4501760018c4a80ab000c6c9404f80063532021c00317c900fe0018ba08077000c5df40378006346a01ac0031a5900be0018d04805b000c5d84027800632fa010c0031a55007e0018c1e8033000c6214015800630b2005c00314a5002627281af187d000e0498487002a000c15f8095001601b40538009009e3e0400c801f004e09f45a5930d006a15e2005c015003e09f40058145002a09f40018ef10032115c77d86150d3e39bc790401f800601f400c40038012013c6a9801f001a000a00fc0090076005471c800b801205ca001c0030176002600494090012013c005801f0266005413e806d090e0254053804f19962b840138f81004201c43a68dbd08ae4e9c2bc93c9006e3fc40428c85031a145a010c01504fa4bf403c401f9d22002e7c0848700160194011400ba47a00240218015009e000c68c8d83162a2c64887874d0ea636f43c382b52026007c0cb858d246e17d40448001007e422c64c8b330042065484e81cd07860d547b54009801202e40058e390029002e00480b91d2202cc017802d00aa013c00580fd148a29240264055802a0a0c001800908ae1042017c009026900b6016801e8053021c7ab8203016100260148009005e015402e807d002a121c04a801f009e195c7c087d30c6a09f497e827d263e17942f88afb000a323c0359301062601dc0a381e680fb3e04032406b89ee323a02ecf8100ca005413e8207009e043c986832f00ba03fa032c485002a115c001810f1df64c344138b05210e0d944a3824c80ab005402a827d090a043c9868715065e194c02ec1411d89015600a804f15c2115c7c08003021e3bec98690870e0200d61ea8826805f121c00a8009012a007c014800308fe03f404586570832025a004c0151c7200540148003090e11fc027802d005e09d400f80fd25f200dc0048160805f013c60e802f283a30da017c01508ae0a84072402d9eb20052014c1cb00290086001804f1ac1000e0108487002a000c04a8f81003a00a40278d53169600d40538019053e4c340878eb307ae04c2010c487002a000c04a802100da029c017804f1f0200a4016806500aa0a7402e8b3f089a01ac69291ff09d225640c78ca480d700bc02780650042121c00a8003012a01b4053805500ba2cfc32b802d1f0200a470c85870b1a366408793b102610156027800315c2121c00a8f81003a00a405c930d021e12144a38130805b121c00a8003012a008403680a7005e013c7c08055005a195c0328b3f1ada1134079825127763c0c7674055800601740858058804300d40108385005e013c24380150006025400e80a718560d4c32b858f012e0de401187150b4226841b7898a8043013c010803580aa0052016cf111a9d00860018487003a005401a8352800b07fc13d400380fa000c03582f08007013c00a8003090e00747888d9a8007000c7ab8203002e021c00a8fa90052113c14194132569000e03e804f1d220664001806d002a008401680af0e9a1d4c00f8de902b64acc002923d013d008603e8015021602bc00f400380fa01ac00f804f1d22066400a8fa90052012c2268f111a4a35b459f8b3d16760a0c88781590e9a1d4c6de8787246e185421e85cf1b3216340cb85f50112073c001802080fb01f4059cab90029025e3e9804f17f5021e1b9934a80fb3a440358065002a121c00e90a5003e03f40058173009e2914524804d247a313a005cc19001630da035c0af00290196788801480bb195c14e92b2806b121c00a8095003e30ac61b863518a100be00a8487003e3d6404a402d986e443c6874021844a128200ac015005a04e400a8035009e008401682bf0c3a121c0178bdf248e008a017c015006a00bc027802d00420a7432b92b3003e01ac2c48be100ca017403a406b8042005401a8657005e0a74959801f009e00b470c80f500fa2eba032c14b00ca3e4c5ef406582aa381c133402f805a013c5bc806517be00bc0358fc9003d01ae016858d248e2f82017c02d009e01945ef802f141e282c0108015006a121c0358be122ba1fc43c480871792032c15f8b9f0152064485a8b8c80cb00b40278a0f141601942c4905117c101960328087802a00d415f8487010d0196027802d00ca2f22043c61b029100b624380210c3a005401a82bf005a008a02dc17d1db500b60168519090a021c782805a805b00b4027808700b6292c5238c4d0896033c00a8035009e00e40108c0d001218d45fd8f5f186d021e00a80350042195c0358039010e0aa4708815304b248b2043c015004200d432b911680d7005401a82bf005e112c757804920a20cdc1a38287282501960108015006a195c8ae87e91d6e20f4138402d805a005401a8021053a01c402ec7550f4e008400a80350cae35a2016c015006a00b4010405b802a00d402780211882) (q (ReplayFast.packedGroup 6 0x60c01580391bae0624040845d1d96030404b806703ea3b7a060d2a30ebe20540cb813f00b74a8c3ae87dd032e00e420d813d00aa02248a291fd218a431c90684db047602f202cc01300b2303409c848304210166009804b00b2016c050940100c1016e02d80ed090631746278e9120a64dec611405b80b606d406f92a30ebe20543c3875b1d6e1d8c0cb82bf278a11447a0818b13620304283858b02864a842b781cf0d8e0f1c0b940df828e04d408b805c80b74a8c3ad805b263a120c951875f102a065c228813f01834a8c3ae87dd032e313486291fd1ee6483202dc7cf028e002c0e580f3099605bc28f8a731a2e0d1408480c11bce007a02cc0130096016c071805901be304c241803901ce1d743ee8ded0bf647f460640e380b6004c4ea8103036a06440718c5d18023164228817f0eb64a64627417f88364314648861f139d038e08181910026016c4ea80e3041d050e20d881c81c74a8c3af88150906038c09fc5070b1605fa071d23101c5040e02d801300b30714025805881c7207c862405b802627541c2803901da051c09c80f30bea065c283858b0eb61d7c40a856f00b604d40e6836f0345016e07681cb00c1004e009801b80b60072009c22109063ebc110801b044a004c5c080a116fe2dbc5b98b7d032e07bc2c58059036a258202cc0a1248a11846e040138906046402c8c151452304c608850700260244081813f01c63d040c590cb037e0af415d886d10ba030209fcc15023230142ec8d7b03ba3032009c0591822305422980b7027e3024009818d035a30142da8cdd08c2050c0a584dd025506b60c680b71452289c08c8d790359004e02c81df182a04fc6048215219628a451384530906004c60285d90b6a06ec4e289cb0d3e19cc2fc41bb8232009463d828104c6458c3749180802702dc5148a270025016602c81910376316c6018c5d0b16141c0a8c15110da074440381cf25420f9c36e85b50e6106ee02c8119004a114c0dd8c010b6a07940ff805083cb046461185d91af6313c2578f43253106ee02c8191036a06ec7a0818b03ca162c2da89ae83cb062c7a08c2f18760fb414d81e4837704640128453090645ec2da8cdd1af6118425f84d100a20bf410286850dde1c4436d409fa2f6038a02cc05918b630cc62e858b027e0c1c0ae8f3918a1016608c8453027e016462c809f02ba06ec611812b095e47ca0ddca5914b606ea02cc13f0232065c1198059064a08e460c8235186d08e651d8a39037501660cb80592402201c6de8fa1185508ce1198c21032e046462682359f421d6c3e78d3f160108ce52a8a57037702dc009c119004a07fc6bc801323ca06b62298483037624749df91b307020da49c58493035904fe05b8119004a05b409f42258442120c00d841b044a2e045bf8b6f16fa065c2c58507044e201c9008b75038a06d45b6815125421b742da840b13a21cb431087090f91089e3f0817e844b3e040224221803608840308e39007e049406e8043032e162c2838073036a021c0a88225000e060c4d6886d100e14fc31789b0844b05442839201100e1dcc04d4073838a01ca110c01b01e6051c03080ed0272076475b841b0a0e116c0cb81cb036a073495086210c52271a0ecc1970eb63e8402e41cb82723adc90081d880374f1400d41858b5211b41108f268037072c6fb81850d6202a422b81851f4a006c01581190986132c15384fe8397072c09d4117a5321d6c3e7811684471ab400e405b88a2016a110c4530b5d016e67f801c800b016c002421d9d222a1a10dc1af2509086624287c30e2a3c3c9864217a3f22c4423880a0822f379c08b4211a0a61d143e68ddb085a03dc69f417f82fe15ba107c04b01bd082e0c6921884074ab457c42018e2a12145328dfd261907e62fd875d09b2459a031c50700c5077e7718c0683bb12bc7a18fa083333dbc95a419383260662082c2a303b90366018810503fe490c06c416ba3b6407209fd063017f02dc0b6876503be0de409f92870cf6081477483e1017d044601580b7022205ac7a741f782de25420f9cde30f8507c638e848309260a0424c41ef96fe0c945ba41e79a72079a0f6c18300562b620f5ccb520fe36720f4d07f1941038e79082fb01c5079e133894d172507964dc8de3135907867d0808483b7169438a8827276e2112022c04503b50776748802c822f3a4400f409d9c6601d2022c275013a120c22a8dc50f62011c0228117129d076e04e84550506374430882eb285907660e28006817f3dbc05f413f816e05b41bc81df153e0d241a1813e83a702a46fb8042839b05440ad81348327063c0c941c980723b9483e875b029a1d3c8878c74838b0de40b681df051e004405b924524120df40b683790a4e0acc09f9287051e0d242d841c39b7e443a062c1510189070604a80da837711543d84195832a04ea0dcc42503c9049e0b6812682570a8409541b1a0e600720d6c80d059506ae04a837a835314b417441a188c2125a0ccc10301c90656092854d01b5064e0cb808a8323065c0c78c00823f06340c792bb0269000e001811e8303000c0e1417d800611220b9c003110105a600192d882cb000c8c3416180062d7a003c003000d057e0018a4e82a7000c5264149800629420a3c00318ad05160018b54827b000c5a6413b80062dea09cc003181d04d60018bfc8267) (ReplayFast.packedGroup 6 0x564064402b890a165c28c8e9f099610ec018891d00561f0c98683d703e63b5479d402b830e09ac0db86f2805300340114015899614b40188207070a0c540758187036a064c06a895d12b64bc434d895f073e0c32006c00500da3a440148115001a035c01b80cf221e1d343a98dbd1bd23e840c68d7108fe032c0158e070b461cac057850d02aa3b1c00a402b831a04540b281e3015d00a67488005001602ec06b8037019e443c020874d1b7a17d46e393f10185002e0068004801310640c5400580120014776800b00272c442308f2f1dc6209c98683771045002e00980290016002400285b71dc63bb42418451036230cc5c08c2527f23142008c115002100a60058009000a004c30e8ee3022a11446bd8fb9097e13442e4801f89ce048491c40138062002400285b708a207fc08a80508023203406c400b80123c24002c009003a002c009801f000a30f408640058d6a001408d85a30022070407e8037019e096438a930d104e08241f382a90f460b4a008c1151d7a02542d18e07005200440158c3d00c900ae0038087005a01ac0ab812b095e13f426c867d22890046242802f0022013a002c6b5022a46740bb85a31c0e12140028fbf1c223c842308ea1057a0aec114857b0b02139482a81d7046d00a604a80f50086008457f8054803f002c00ccc3d00b9004e0048d6f002500562428369047e15d427e40139d22007c00e81470032002c242805d0023414c9bd400b80c200240058d6f0031002e0048d6f0012004c005800702ea0604079801d028e3a4400f82a10dc6048c25884b302a6052415f8083107e186430b87b3109604c2005c013026a03b400e800902f2002c0ca819d0a263b943ad8775056a3d5c09b801101360172005c40900163e0404c802901a1004e005801d0012004c0ca801d028e3a4400f805d1bce1f346de9053034e3b92009c163022a026417783bd083e4b42004c01b002a00ac02280bd008a00ac00a80e7002600540158045042e28fc521800918810116015820d0056120c00a80131892302c6148c47032e011461a8809030a3112022c0131816311c0cb802b008a2fe428993c5188a162c0a840458026302c00a8c29188e00ac8ff8c1b02da0de4943848305020bcc05580bf01f22dda015c0150026035c05d801901fa00ac0118ebd01960114003829b07da057402d80cb000e02ec0ae80af031e143438a85a1090a02e405a88270c9a299415e908f0206148c76e86c502821c9c0678e0d21da015a02dc419022204ba022c0230056060c7658080802b48f400980151bae302c6238045278a375c6248c35032e120c622858b0a0e48041138806808b004c00a8dd71816311c0cb8385038a2fe4289804516ee4a8c3ad875f0eea20549e28c450b16080a022cdd7147e0112023c0b7006205b418a92e323c6049c06384f30341005600980bb0032005475e80cb008e02bc3448171019d011e05c80b521e206bc1004015805602ec06b80c31c72036c01c92a30eb63adc03980af217a032c2c59201018a3b7c976800701ee02b425792548027004c111801300b60054023804b042e011c05480c1007a044c07f825921c606340c790f1012d03060548047187a013c032d0bf00c902a6023804b0152134c77d930d03aa3c82023c047017b0f1410b4047890a011c06080bd024a05847c084570b424c34087894701c502f602380c1017a00fc035802d010e3fbc94c40bd88ae046475e81170b424ecc05e411b800e0b6c14d802e822f00ac0c18081a61a0fec0408461020503060608117007d030675e80c103a601ac04391dd02e1045e75e80c18232115c13e84d5267e35e405ecefb261a1c1c6f185231d65011e76581112619005602d8013008e012c10b804700b6004c20d8147027205240a9801500ba030409a818f214e4314871875b0eba17542e882550f9e1f7421691fd228a128c28a80bd08b503060a3801500ba2bfc00f8031094e02dc08f816f0135011e02d8013008e039c0604103a7ee200c75940e7842e046401291f9162207c4230859f0c7e11449e28117020609f407384d522c6062c97f4117867a06cc7594103823247e458881f10b3e18fc22880e309ca3d4a073c217090a027a060c0a70276057c005819a801301040048119162247e40f887010181016608c803104f2387c2769162808f004c292805b090a01642cf8217162247e4228863f043607c40238f8101c70464012870122c6046c2e440df804a149405b8485162605b4a0f876505f6091c0dc4047962247e40f882170b3e18fc02340c188a2167c197918103f2076a023d2fb008e005c13e80251f024b7c0cc405980b2129a04dc0391ffe3e8202dd23d002501661d1931d0275004e00d801300b2016c06080df013606d46eb80ff0326001c74883d9004e176415089c50c06270a06fc0730135030676580df030600ac01c8dd701ca0204073845d0eba1f7421182d080b7016400980c100b6026e106806080b7375c02d810b00e6064c86290e30b9e1764128931f0069016e6eb80070072065c951875b0eba1dd43e7874901c6016c04b8513029e026a02dc0391bae001c951875b1d6e1f3c3ae874901c6480485e805a81c700ac75f40c18182037c0c1802b1bae042c040845d00ee414c3e68de7045e00d2060c0c101bf07b403040c1a5461d743a4875b0f9e))) (q (ReplayFast.packedGroup 6 0x149400a8005001e002c027829d24ae1d346de8eb3031a01ac006d3f12319002e0038009800200340014007800214940078005003a001c07f80b309ae3a92003c0010a4a0054007801d000e056c005800f000e056c000852500260a740044013801e001c0ad80010a4a0054002819f0075001e00e8013000e019a009c0170002003c0098ea4800f001c0004017800a000400380f4802b000407d800280271d346de820b1f41003e007801180060cb4000400f80061cf400c8000801b121419580548017067c0924009a1a2014a003c30f0005001691e800180064d1c0018001001e0014048800702aa3e0c0584007800a000400780e5000e024400482d0800f00140c9800f0002000c0588f1100150016000801d001e03fc00184cf006602dc00280b1002200fc006814b02d23a3c06a800701ee0c5401382a31e79003600782d10002003c001801d01fe00cc26780050162004401f80e524d6141c037874d001a001c115817a802302dc08c8e8f02960042007c001001e004c0078015028a007408581330002000c2678033016e0014077815b21ce1d543e08017031a006c00386e3054a10e42f185ef0b9e4efc158836d038e0e9200dc06d02da478c1208034802f0004007801501ba000c01984cf000a03bc8ac90e6802b003c00e810b0002000c78880ef02b60044009c08b20fe01da008c4cf1d02173c176800704d20ac2007c00100da00740018197001e028c00981b5002e002c0a5814d02fa079c04b808925461d6c00a874f221e024a005c00b0021005e0cb801d043e049404380e1053a041401d4013899e00cc05b80050026052c0b4815b01aa001c0218067062a4a8c0e18020802702dc0cb84cf0022087c283858b024a05ec003816d23c63a3c01680f705460272008d26b0085003e000800f00063c440cb801100261d340fd40139b7a09b40f04011811241fc02a400f8006133c740844d02320004019806d016e0bb406981291c3e01a400b8f57014d003600e8b3300450006001873d0016007409c80ed028e05240a980f3032e141c2c5800d026a0734000813b00724a8c170875f102a01349564001827203cc00681cd026a012c2c58507032e000c214886d03a212940ec8807039e1dd497692a106aa480c349800102022062006c01d028e04e400180b7001a04ec951875b1d6e4804003816d1d1e03dc24d400d803a051c00182ed000e480475b81d880173e0c00140098082084a002cf3b021229ca001c01b000a01b400180090026000c00491f9162207c4230859f0c7e1144002806d261a3acc4138103035e0b7c1bb80df23ae105c268833106ca01642e44009800611449e28483000a0024005800d022a16dc8af84610ec23ee425784bf09ce0cf40d2801f278a001403c801100fe01d43a6800f02cd00469e2806d0836309c038874d0ea6003c6f48011011a06a403182610a81007e502830700da01bc3a690531aa632a46ce80e902d500466b68d99011e3292006c00900061144002806d001a00140368003278a002c008818b0012046401284510b6a00a46bd805125e2005c06692fb106e415a008c00900061144002806d001a0014001800900164f14241806d023216d441c80291af6118425f84d109ce1b1407892e91cde1cc2005c00308a2002c08a912d00061144005811502f202ac771800900221d847dc85c9097e007a008c4510b6e0042005c00900060014036800b067a1a0c27380298b6a500405081191ea5002e004800308a24f14241800500da002c2da88392802118405091d7004a04648c084af097e0144273801701e24beca0f802919d236449668d8e80530a4c014938119c2360c1908d8080533e843ad874f221e027c9c08cbb00f631d2005c45100da002c006c0a123ed002e22893c50906009408c85b5107246046bd846100a212bc25f801709ce4bec078941f001a041c005806f0e9a003c4368ca8801b4f1472d800d0e9a003c63b8cbd215e349a006cea500bd002e0f58cfc8013000c9e280051e12002ca08802f1f020024006800f0e9a0874038400d99d236446c7821f17b500260018f0909060024023800c8013001400193c51e12002ca08802f001207a467440099e120a4c00293c5282200bc036802b005212bc004402f99c2360c1188d8080573e843ad874f221e32ec0e48bac80133c2422893c504ee504c0044029805233846c192cd1b0100a6149806d00823e843ad874f005249ac0fd83c880532e745ec8bd7143642aa007c7d91b7a120c8bd85b50082371c15486510ca617ec30087170886423c26c8f52801b114424185b508161cbc3988eeb0e2e421c137908f1af612fc12b940105ba465a004c315006208b40fe800f1da60474084908f056e0fe41724003800a01b40068003012a029401485a30c7e002423f8e070ab604540de86b5030201bc3a6802b00f225444bc8469070604b44b8871510361fec4c0402ba8160432004d06105f20862001c029001a001403680a7005611fc00180091dfa10641d440098876168477d863f160a17fc32e400380da029c103802f000e05a403787550f824c3477d83e70dba002400182a5007900261d38f3f0012255a017c91d00da06ac018843b0b423bec31f80490ddd00ae014855b001a001403680a70a5a165c265802b13aa001c77e897912ee4c344be81f303ee) (q (ReplayFast.packedGroup 2 0x1c07f800501663a943a68dbd27f60002003c01d001604340058007002a003c0008013053a002492b874d1b7a01ac042818f0019002600580088027002c002804e8017001c007801d001641fc04b400b800e0054002800f0002002c14e807b047a021a005d07f00f9001e00382d1000e007408680070002) (ReplayFast.packedGroup 0 0x2131400140018022001c168800f003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37674 : (runProg 6 (evenMask 217) (s37674,get4 s37674 0) p37674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h2 h7 h8 h36 h38 h39 h55 h71 h74 h85 h86 h99 h108 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37674 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z5985,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1642 128),Z6927,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u119 (R u116 Z2627 116) 119)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3884,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u116 Z1033 116),Z6303,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1986 101),Z7332,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4432 u36 36),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1307,Z6503,Z1307,Z1307⟩,⟨(R (R u108 Z2274 108) u124 124),Z7502,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3201⟩,⟨⟨Z713,(R (R Z4812 u8 8) u86 86),Z713,Z713⟩,⟨(R u85 Z1493 85),Z6728,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,(R Z7735 u99 99),Z2432,Z2432⟩,Z3465⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z6018,Z913,Z913⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6953,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2755⟩,⟨⟨(R Z400 u71 71),(R Z4028 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1113,Z6337,Z1113,Z1113⟩,⟨(R Z2063 u120 120),Z7359,(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z610 108),Z4548,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1363 27),Z6540,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z7528,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u7 Z744 7),(R Z4888 u8 8),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1521,Z6785,Z1521,Z1521⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7805,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3816,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z967 91),Z6063,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6992 u99 99),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R (R (R Z2802 u86 86) u117 117) u120 120)⟩,⟨⟨(R u74 Z497 74),Z4184,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1202,Z6370,Z1202,Z1202⟩,⟨Z2148,Z7405,Z2148,Z2148⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4696 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),(R Z6581 u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z7640,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3339⟩,⟨⟨Z781,(R Z5209 u86 86),Z781,Z781⟩,⟨(R u27 Z1554 27),Z6823,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2493 57),Z3603⟩⟩,⟨⟨⟨Z188,Z3859,Z188,Z188⟩,⟨(R Z1012 u52 52),Z6235,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1891 101),Z7295,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u27 Z531 27),(R Z4320 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1244,(R Z6460 u99 99),Z1244,Z1244⟩,⟨(R Z2194 u44 44),(R Z7444 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3168⟩,⟨⟨(R Z694 u10 10),(R Z4777 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1422 91),Z6656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,(R Z7688 u99 99),Z2388,Z2388⟩,Z3388⟩,⟨⟨Z819,(R (R Z5784 u36 36) u120 120),Z819,Z819⟩,⟨(R u91 Z1596 91),(R Z6851 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2568 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R Z5993 u99 99),Z884,Z884⟩,⟨Z1646,Z6935,Z1646,Z1646⟩,(R u116 Z2689 116)⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R Z3980 u8 8),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6307,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z7337,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4456 u120 120),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1330 u10 10),Z6513,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2281 37),Z7507,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3211⟩,⟨⟨Z717,(R (R Z4834 u8 8) u120 120),Z717,Z717⟩,⟨Z1502,Z6768,Z1502,Z1502⟩,⟨Z2437,Z7743,Z2437,Z2437⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,Z6044,Z925,Z925⟩,⟨Z1712,Z6972,Z1712,Z1712⟩,Z2762⟩,⟨⟨(R Z404 u71 71),(R (R Z4040 u8 8) u124 124),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1148,Z6353,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z7367 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z621,(R Z4568 u36 36),Z621,Z621⟩,⟨(R u27 Z1369 27),Z6548,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),(R Z7536 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z754,(R (R Z4899 u8 8) u120 120),Z754,Z754⟩,⟨Z1527,Z6794,Z1527,Z1527⟩,(R u108 Z2472 108),Z3551⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3827,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z977 91),(R Z6067 u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1857,Z6998,Z1857,Z1857⟩,(R u119 Z2850 119)⟩,⟨⟨(R u74 Z504 74),(R Z4240 u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1210,Z6378,Z1210,Z1210⟩,⟨(R u108 Z2155 108),Z7424,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),(R Z4724 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),(R Z6591 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2372,Z7647,Z2372,Z2372⟩,Z3353⟩,⟨⟨Z789,(R (R Z5219 u86 86) u124 124),Z789,Z789⟩,⟨(R u27 Z1565 27),(R Z6830 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2516 121),Z3619⟩⟩,⟨⟨⟨Z192,Z3863,Z192,Z192⟩,⟨Z1018,Z6256,Z1018,Z1018⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7299,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z548 91),(R Z4336 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1251 u86 86) u120 120),Z6469,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u108 Z2250 108),Z7450,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3184 u64 64)⟩,⟨⟨Z701,(R Z4788 u8 8),Z701,Z701⟩,⟨(R u91 Z1428 91),Z6664,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z7694,Z2401,Z2401⟩,Z3432⟩,⟨⟨Z824,Z5955,Z824,Z824⟩,⟨Z1617,Z6860,Z1617,Z1617⟩,(R u116 Z2578 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z5997,Z896,Z896⟩,⟨(R u128 Z1650 128),Z6940,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z392,(R Z3996 u8 8),Z392,Z392⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6312,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2044,Z7345,Z2044,Z2044⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z602 74),(R Z4476 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1345 74),Z6523,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2290 37),Z7514,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨Z728,(R (R Z4861 u8 8) u36 36),Z728,Z728⟩,⟨Z1509,Z6773,Z1509,Z1509⟩,⟨(R (R Z2458 u44 44) u64 64),Z7760,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3789,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z932 u86 86),Z6048,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,Z6977,Z1755,Z1755⟩,Z2771⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1175 85),Z6362,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2122,Z7383,Z2122,Z2122⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z640 u5 5),(R Z4584 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),Z6560,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2336,Z7552,Z2336,Z2336⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z766,(R Z5069 u120 120),Z766,Z766⟩,⟨Z1536,Z6798,Z1536,Z1536⟩,Z2476,Z3574⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3833,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z989,Z6071,Z989,Z989⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7006 u99 99),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩,⟨⟨(R u74 Z508 74),Z4280,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1219,Z6390,Z1219,Z1219⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7429,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z675,(R (R Z4753 u8 8) u86 86),Z675,Z675⟩,⟨(R u27 Z1398 27),Z6608,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2377,(R Z7655 u99 99),Z2377,Z2377⟩,Z3375⟩,⟨⟨(R Z803 u8 8),(R Z5294 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),Z6836,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2547,Z3635⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3873,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z6269,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1935 101),Z7308,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4356 u86 86) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6484,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2260 108),(R Z7458 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3192⟩,⟨⟨Z705,(R (R Z4801 u8 8) u86 86),Z705,Z705⟩,⟨Z1470,Z6717,Z1470,Z1470⟩,⟨Z2414,(R Z7702 u99 99),Z2414,Z2414⟩,Z3439⟩,⟨⟨Z828,Z5968,Z828,Z828⟩,⟨(R Z1629 u64 64),Z6917,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2582 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u2 2),Z6005,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1659,Z6948,Z1659,Z1659⟩,(R u37 Z2708 37)⟩,⟨⟨Z396,(R (R Z4012 u8 8) u36 36),Z396,Z396⟩,⟨Z1109,Z6317,Z1109,Z1109⟩,⟨Z2059,(R Z7353 u99 99),Z2059,Z2059⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4516 u36 36),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u74 Z1352 74),(R Z6535 u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2304 101),(R Z7522 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u7 Z735 7),(R (R Z4866 u8 8) u36 36),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1515,Z6781,Z1515,Z1515⟩,⟨Z2463,(R Z7782 u99 99),Z2463,Z2463⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z941 27),Z6058,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1762,Z6984,Z1762,Z1762⟩,(R Z2779 u38 38)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4132 u86 86),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u119 Z1183 119),(R Z6366 u99 99),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7400,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u91 Z1383 91),(R Z6572 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R Z7634 u99 99),Z2348,Z2348⟩,Z3322⟩,⟨⟨(R Z775 u71 71),(R Z5091 u86 86),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1545,Z6818,Z1545,Z1545⟩,(R u128 (R u108 Z2480 108) 128),Z3589⟩⟩,⟨⟨⟨Z175,Z3841,Z175,Z175⟩,⟨Z1001,Z6082,Z1001,Z1001⟩,⟨(R u37 Z1885 37),Z7022,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨(R u27 Z515 27),(R Z4300 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1227 u8 8),Z6451,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,Z7436,Z2170,Z2170⟩,(R u121 Z3150 121)⟩,⟨⟨Z685,(R (R Z4769 u8 8) u86 86),Z685,Z685⟩,⟨(R u27 Z1402 27),Z6612,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2381,Z7664,Z2381,Z2381⟩,Z3382⟩,⟨⟨Z812,(R (R Z5490 u86 86) u120 120),Z812,Z812⟩,⟨(R u91 Z1586 91),Z6843,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2560,Z3642⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z3880,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1029,Z6294,Z1029,Z1029⟩,⟨(R u101 Z1939 101),Z7312,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z570,(R Z4408 u120 120),Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6497 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7474,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u74 Z709 74),(R (R Z4806 u8 8) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u85 Z1481 85),(R Z6722 u99 99),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2427,Z7718,Z2427,Z2427⟩,Z3446⟩,⟨⟨(R u1 Z840 1),Z5973,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1634,Z6922,Z1634,Z1634⟩,Z2592,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5986,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,Z6929,Z1643,Z1643⟩,(R u116 Z2676 116)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3885,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u116 Z1034 116),Z6304,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z7333,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4444,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1318,Z6504,Z1318,Z1318⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z7503 u99 99),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3203⟩,⟨⟨(R u74 Z714 74),(R Z4815 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1496,Z6764,Z1496,Z1496⟩,⟨Z2433,(R Z7736 u99 99),Z2433,Z2433⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z918,Z6020,Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6954,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2757⟩,⟨⟨(R Z401 u71 71),(R Z4032 u8 8),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1114,Z6338,Z1114,Z1114⟩,⟨(R u57 Z2067 57),(R Z7362 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z611 108),(R Z4556 u36 36),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1364 27),Z6545,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),(R Z7531 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3300 128)⟩,⟨⟨Z747,(R (R Z4891 u8 8) u124 124),Z747,Z747⟩,⟨Z1523,Z6787,Z1523,Z1523⟩,⟨(R u108 Z2468 108),Z7809,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z970 91),Z6064,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1789 u36 36),Z6993,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2803 u86 86) u117 117) u120 120)⟩,⟨⟨(R u74 Z498 74),Z4208,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1205,Z6371,Z1205,Z1205⟩,⟨(R u74 Z2150 74),Z7406,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3105⟩,⟨⟨(R Z666 u69 69),Z4704,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),(R Z6582 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),(R Z7643 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3341⟩,⟨⟨Z783,(R (R Z5212 u36 36) u86 86),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6824,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨Z189,Z3860,Z189,Z189⟩,⟨(R Z1014 u52 52),Z6237,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1894 101),Z7296,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u91 Z541 91),(R Z4324 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1248 u86 86),Z6461,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2197 108),Z7445,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3178⟩,⟨⟨(R u74 Z698 74),(R (R Z4780 u8 8) u120 120),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1423 91),Z6661,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z7689,Z2389,Z2389⟩,Z3390⟩,⟨⟨Z820,Z5899,Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z6853 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2570 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3746,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z887,(R Z5994 u99 99),Z887,Z887⟩,⟨(R u128 Z1647 128),Z6936,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,⟨⟨(R (R u7 (R Z326 u5 5) 7) u39 39),(R Z3984 u8 8),(R (R u7 (R Z326 u5 5) 7) u39 39),(R (R u7 (R Z326 u5 5) 7) u39 39)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z6308,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7340,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u57 Z2948 57)⟩,⟨⟨Z596,(R Z4460 u124 124),Z596,Z596⟩,⟨(R Z1331 u10 10),Z6515,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2284 37),Z7509,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z721,(R Z4842 u8 8),Z721,Z721⟩,⟨Z1504,Z6769,Z1504,Z1504⟩,⟨Z2439,Z7745,Z2439,Z2439⟩,Z3479⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3784,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z929,Z6045,Z929,Z929⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6973 u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2764⟩,⟨⟨Z405,(R Z4044 u8 8),Z405,Z405⟩,⟨(R u7 Z1154 7),Z6355,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u121 Z2096 121),Z7371,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2998 u124 124)⟩,⟨⟨Z622,(R Z4572 u36 36),Z622,Z622⟩,⟨(R u27 Z1371 27),Z6550,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2325,Z7540,Z2325,Z2325⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z757,(R Z4911 u36 36),Z757,Z757⟩,⟨Z1529,Z6795,Z1529,Z1529⟩,(R u128 (R u108 Z2473 108) 128),Z3564⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u91 Z979 91),(R Z6068 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7001 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u119 Z2852 119)⟩,⟨⟨(R u74 Z505 74),(R Z4256 u86 86),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1212,Z6379,Z1212,Z1212⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7425 u99 99),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z671,(R Z4745 u8 8),Z671,Z671⟩,⟨(R u91 Z1393 91),(R Z6592 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z7649,Z2374,Z2374⟩,Z3359⟩,⟨⟨Z790,(R Z5220 u86 86),Z790,Z790⟩,⟨(R u27 Z1566 27),Z6831,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2523 121),Z3620⟩⟩,⟨⟨⟨Z193,Z3864,Z193,Z193⟩,⟨(R u116 Z1019 116),(R Z6257 u99 99),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1932 101),Z7301,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z550 91),(R Z4344 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1252 u120 120),Z6471,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2251 108),(R Z7453 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u74 Z702 74),(R (R Z4789 u8 8) u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1446 u124 124),Z6680,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2403 u39 39),(R Z7697 u99 99),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3433⟩,⟨⟨Z825,Z5956,Z825,Z825⟩,⟨Z1618,Z6869,Z1618,Z1618⟩,(R u116 Z2579 116),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z5998,Z898,Z898⟩,⟨(R u128 Z1651 128),Z6941,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,⟨⟨Z393,(R Z4000 u8 8),Z393,Z393⟩,⟨Z1106,(R Z6313 u99 99),Z1106,Z1106⟩,⟨Z2052,Z7347,Z2052,Z2052⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z603 74),Z4484,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1347 74),Z6524,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2291 37),Z7516,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u7 Z729 7),(R (R Z4862 u8 8) u36 36),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1510,Z6774,Z1510,Z1510⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7770 u99 99),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3791,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z933,Z6053,Z933,Z933⟩,⟨Z1759,Z6979,Z1759,Z1759⟩,(R Z2776 u38 38)⟩,⟨⟨(R Z429 u10 10),(R Z4084 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1176 85),Z6363,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2134,Z7385,Z2134,Z2134⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z642 u5 5),(R Z4588 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),(R Z6569 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,Z7554,Z2341,Z2341⟩,Z3317⟩,⟨⟨(R Z771 u71 71),(R Z5070 u124 124),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1538,Z6800,Z1538,Z1538⟩,(R u128 Z2477 128),Z3575⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3835,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z992,Z6072,Z992,Z992⟩,⟨(R u108 Z1862 108),Z7010,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩,⟨⟨(R u74 Z509 74),Z4288,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1222 u8 8),Z6391,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2160,Z7431,Z2160,Z2160⟩,(R u121 Z3137 121)⟩,⟨⟨Z679,(R (R Z4758 u8 8) u36 36),Z679,Z679⟩,⟨(R u27 Z1399 27),Z6609,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2378,(R Z7657 u99 99),Z2378,Z2378⟩,Z3376⟩,⟨⟨Z805,(R (R Z5323 u86 86) u120 120),Z805,Z805⟩,⟨(R u91 Z1580 91),(R Z6839 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2551,Z3637⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3874,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1026,Z6281,Z1026,Z1026⟩,⟨(R u101 Z1936 101),Z7309,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4360 u86 86) u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6493,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),Z7462,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3194⟩,⟨⟨Z706,(R (R Z4802 u8 8) u86 86),Z706,Z706⟩,⟨(R u85 Z1475 85),Z6719,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2415,Z7706,Z2415,Z2415⟩,Z3441⟩,⟨⟨Z829,Z5969,Z829,Z829⟩,⟨(R Z1630 u64 64),Z6918,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u116 Z2583 116),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u2 2),Z6006,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6949,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2722 u21 21) u55 55)⟩,⟨⟨Z397,(R Z4016 u8 8),Z397,Z397⟩,⟨Z1110,Z6320,Z1110,Z1110⟩,⟨(R Z2060 u120 120),Z7354,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4532,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u74 Z1353 74),Z6537,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2307 101),Z7523,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u7 Z738 7),(R (R Z4879 u8 8) u120 120),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1518,Z6782,Z1518,Z1518⟩,⟨(R u128 Z2464 128),(R Z7784 u99 99),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z6060,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,Z6986,Z1763,Z1763⟩,Z2796⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6367 u99 99),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u108 Z2144 108),Z7401,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z650,Z4676,Z650,Z650⟩,⟨(R u91 Z1384 91),(R Z6577 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z7635,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3327⟩,⟨⟨(R Z776 u71 71),(R Z5100 u86 86),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1547 u86 86),Z6819,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u128 Z2481 128),Z3591⟩⟩,⟨⟨⟨Z177,Z3843,Z177,Z177⟩,⟨Z1003,Z6084,Z1003,Z1003⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z7024,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨(R u27 Z518 27),(R Z4304 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z6456,Z1232,Z1232⟩,⟨Z2181,Z7438,Z2181,Z2181⟩,(R Z3155 u117 117)⟩,⟨⟨Z686,(R Z4771 u8 8),Z686,Z686⟩,⟨(R u27 Z1403 27),Z6617,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z7673,Z2382,Z2382⟩,Z3384⟩,⟨⟨Z814,(R (R (R Z5503 u86 86) u120 120) u124 124),Z814,Z814⟩,⟨(R u91 Z1590 91),Z6845,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2561,Z3644⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1030 116),Z6295,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1940 101),Z7314,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z582,Z4416,Z582,Z582⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6500 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),Z7476,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u74 Z710 74),(R (R (R Z4809 u8 8) u86 86) u120 120),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u85 Z1482 85),Z6723,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,Z7720,Z2429,Z2429⟩,Z3449⟩,⟨⟨(R Z852 u21 21),Z5974,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u128 Z1636 128),(R Z6923 u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2594,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5988,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,Z6932,Z1644,Z1644⟩,(R u116 Z2677 116)⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z3886,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨(R u116 Z1035 116),Z6305,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z7334 u99 99),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z592 74),Z4448,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1322,Z6509,Z1322,Z1322⟩,⟨Z2276,Z7504,Z2276,Z2276⟩,Z3204⟩,⟨⟨(R u74 Z715 74),(R (R Z4822 u8 8) u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1500,Z6765,Z1500,Z1500⟩,⟨Z2434,(R Z7738 u99 99),Z2434,Z2434⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3776,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z923,Z6040,Z923,Z923⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6956,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2758⟩,⟨⟨(R Z402 u71 71),(R (R Z4035 u8 8) u120 120),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1115,Z6339,Z1115,Z1115⟩,⟨(R u57 Z2070 57),(R Z7364 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z618,(R Z4560 u36 36),Z618,Z618⟩,⟨(R u27 Z1365 27),Z6546,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2317 101),(R Z7533 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z751,(R Z4892 u8 8),Z751,Z751⟩,⟨Z1524,Z6788,Z1524,Z1524⟩,⟨(R u128 Z2469 128),Z7834,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),(R Z6065 u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1855 108),Z6995,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2804 u86 86) u117 117)⟩,⟨⟨(R u74 Z499 74),(R Z4216 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1206,Z6372,Z1206,Z1206⟩,⟨(R u74 Z2152 74),Z7408,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z668 u69 69),(R (R Z4712 u120 120) u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),(R Z6584 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,Z7644,Z2361,Z2361⟩,Z3351⟩,⟨⟨Z784,(R Z5216 u86 86),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6826,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨Z190,Z3861,Z190,Z190⟩,⟨(R Z1015 u52 52),Z6250,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1895 101),Z7297,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z544 91),(R Z4328 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6463,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2203 108),Z7447,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z699,(R Z4785 u8 8),Z699,Z699⟩,⟨(R u91 Z1425 91),Z6662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z7691,Z2392,Z2392⟩,Z3401⟩,⟨⟨Z822,(R Z5918 u99 99),Z822,Z822⟩,⟨(R u91 Z1598 91),Z6857,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2571 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z890,(R Z5995 u99 99),Z890,Z890⟩,⟨(R u128 Z1648 128),(R Z6937 u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,⟨⟨Z390,(R Z3988 u8 8),Z390,Z390⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),Z6309,(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z7343,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z598 108),Z4464,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1332 u10 10),Z6521,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u37 Z2285 37),Z7512,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z724,(R (R Z4855 u8 8) u120 120),Z724,Z724⟩,⟨Z1505,(R Z6770 u99 99),Z1505,Z1505⟩,⟨Z2444,Z7754,Z2444,Z2444⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u86 86),Z6046,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6974,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,Z2766⟩,⟨⟨Z406,(R Z4048 u8 8),Z406,Z406⟩,⟨(R u7 Z1156 7),Z6359,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨Z2112,Z7372,Z2112,Z2112⟩,Z2999⟩,⟨⟨Z631,(R (R Z4576 u36 36) u120 120),Z631,Z631⟩,⟨(R u27 Z1376 27),Z6552,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2329,Z7541,Z2329,Z2329⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z760,(R Z5058 u86 86),Z760,Z760⟩,⟨Z1530,Z6796,Z1530,Z1530⟩,(R u108 Z2474 108),Z3569⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3829,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z980 91),Z6069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1859 108),(R Z7003 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩,⟨⟨(R u74 Z506 74),Z4264,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1214,Z6380,Z1214,Z1214⟩,⟨(R u108 Z2157 108),Z7426,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z673,(R Z4751 u8 8),Z673,Z673⟩,⟨(R u27 Z1395 27),Z6605,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2375,(R Z7652 u99 99),Z2375,Z2375⟩,Z3372⟩,⟨⟨(R Z799 u8 8),Z5236,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6833,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2537 u117 117),Z3632⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1021,Z6261,Z1021,Z1021⟩,⟨(R u101 Z1933 101),Z7302,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z554 91),(R Z4348 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1253 u86 86) u120 120),Z6472,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u108 Z2253 108),(R Z7455 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u74 Z703 74),(R (R Z4795 u8 8) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,⟨(R Z2404 u39 39),(R Z7699 u99 99),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3436⟩,⟨⟨Z826,Z5965,Z826,Z826⟩,⟨Z1620,Z6871,Z1620,Z1620⟩,(R u116 Z2580 116),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z5999,Z901,Z901⟩,⟨(R u128 Z1652 128),Z6943,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,⟨⟨Z394,(R Z4004 u8 8),Z394,Z394⟩,⟨Z1107,(R Z6315 u99 99),Z1107,Z1107⟩,⟨Z2055,Z7348,Z2055,Z2055⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4488,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1350 74),(R Z6533 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2294 37),Z7517,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨(R u7 Z732 7),(R (R (R Z4864 u8 8) u36 36) u120 120),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1511,Z6776,Z1511,Z1511⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7771 u99 99),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u86 86),Z6055,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1760,Z6982,Z1760,Z1760⟩,(R Z2777 u38 38)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4108 u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6364,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7389,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z643 u5 5),(R Z4608 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),(R Z6570 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z7558,Z2342,Z2342⟩,Z3319⟩,⟨⟨(R Z772 u71 71),Z5071,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1539,Z6801,Z1539,Z1539⟩,(R u128 (R u108 Z2478 108) 128),Z3577⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,⟨Z995,Z6078,Z995,Z995⟩,⟨(R u116 Z1863 116),Z7011,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u119 (R Z2858 u117 117) 119)⟩,⟨⟨(R u74 Z510 74),Z4292,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1224 u8 8),Z6392,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u74 Z2161 74),Z7434,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3138 121)⟩,⟨⟨Z680,(R (R Z4764 u8 8) u120 120),Z680,Z680⟩,⟨(R u27 Z1400 27),Z6610,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2379,Z7661,Z2379,Z2379⟩,Z3378⟩,⟨⟨Z808,(R (R Z5439 u86 86) u120 120),Z808,Z808⟩,⟨(R u91 Z1584 91),Z6840,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2558,Z3639⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3875,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1027,Z6283,Z1027,Z1027⟩,⟨(R u101 Z1937 101),Z7310,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z560,(R Z4364 u86 86),Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6495,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2264 108),Z7463,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z707,(R (R (R Z4803 u8 8) u36 36) u86 86),Z707,Z707⟩,⟨Z1476,Z6720,Z1476,Z1476⟩,⟨Z2420,Z7707,Z2420,Z2420⟩,Z3443⟩,⟨⟨Z830,Z5971,Z830,Z830⟩,⟨(R Z1631 u64 64),Z6920,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2586,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z908 u2 2),Z6008,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6950 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2753⟩,⟨⟨Z398,(R Z4020 u8 8),Z398,Z398⟩,⟨Z1111,Z6325,Z1111,Z1111⟩,⟨(R Z2061 u120 120),Z7356,(R Z2061 u120 120),(R Z2061 u120 120)⟩,Z2972⟩,⟨⟨Z608,(R Z4539 u120 120),Z608,Z608⟩,⟨Z1355,Z6538,Z1355,Z1355⟩,⟨(R u101 Z2310 101),Z7525,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u7 Z739 7),(R (R Z4885 u8 8) u120 120),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1519,Z6783,Z1519,Z1519⟩,⟨Z2465,(R Z7788 u99 99),Z2465,Z2465⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z954 27),Z6061,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6987,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z6368 u99 99),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u108 Z2145 108),(R Z7402 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z654,(R Z4680 u120 120),Z654,Z654⟩,⟨(R u91 Z1385 91),(R Z6579 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z7637,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3331⟩,⟨⟨Z777,Z5115,Z777,Z777⟩,⟨(R Z1550 u86 86),(R Z6820 u99 99),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2488,Z3596⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z1006,Z6092,Z1006,Z1006⟩,⟨(R u101 Z1889 101),Z7028,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1233,(R Z6457 u99 99),Z1233,Z1233⟩,⟨Z2188,Z7439,Z2188,Z2188⟩,Z3158⟩,⟨⟨Z687,(R Z4775 u8 8),Z687,Z687⟩,⟨(R u27 Z1404 27),Z6619,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2383,Z7675,Z2383,Z2383⟩,Z3385⟩,⟨⟨Z817,(R (R Z5504 u86 86) u120 120),Z817,Z817⟩,⟨(R u91 Z1591 91),(R Z6848 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2562 u52 52),Z3645⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3882,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u116 Z1031 116),Z6296,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1941 101),Z7315,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4424,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6501,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7480,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3199 128)⟩,⟨⟨Z711,(R (R (R Z4810 u8 8) u86 86) u124 124),Z711,Z711⟩,⟨Z1483,Z6725,Z1483,Z1483⟩,⟨Z2430,Z7724,Z2430,Z2430⟩,Z3451⟩,⟨⟨(R u65 Z859 65),Z5975,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,Z6924,Z1640,Z1640⟩,(R (R Z2616 u52 52) u55 55),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,Z5992,Z883,Z883⟩,⟨(R u128 Z1645 128),Z6934,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u116 Z2683 116)⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R Z3976 u8 8),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨Z1036,Z6306,Z1036,Z1036⟩,⟨Z2011,Z7335,Z2011,Z2011⟩,Z2946⟩,⟨⟨(R u74 Z593 74),Z4452,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1329,Z6512,Z1329,Z1329⟩,⟨(R u37 Z2278 37),Z7506,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3209⟩,⟨⟨(R u74 Z716 74),(R Z4832 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1501,Z6767,Z1501,Z1501⟩,⟨Z2435,Z7742,Z2435,Z2435⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z6042,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6971,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2760⟩,⟨⟨(R Z403 u71 71),(R (R Z4036 u8 8) u120 120),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1117 u21 21),Z6340,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u57 Z2074 57),(R Z7365 u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z619,(R Z4564 u36 36),Z619,Z619⟩,⟨(R u27 Z1368 27),Z6547,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),(R Z7534 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z753,(R (R (R Z4898 u8 8) u120 120) u124 124),Z753,Z753⟩,⟨Z1526,Z6790,Z1526,Z1526⟩,(R u128 Z2471 128),Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z973 91),(R Z6066 u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1856 116),Z6996,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u119 Z2849 119)⟩,⟨⟨(R u74 Z501 74),(R Z4239 u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1208,Z6377,Z1208,Z1208⟩,⟨(R u108 Z2154 108),Z7423,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z669 u69 69),(R Z4716 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),(R Z6589 u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z7646,Z2371,Z2371⟩,Z3352⟩,⟨⟨Z787,(R (R Z5218 u86 86) u120 120),Z787,Z787⟩,⟨(R u27 Z1560 27),Z6829,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2506 57),Z3616⟩⟩,⟨⟨⟨Z191,Z3862,Z191,Z191⟩,⟨Z1016,Z6252,Z1016,Z1016⟩,⟨(R u101 Z1898 101),(R Z7298 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4332 u36 36) u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1250 u86 86) u120 120),Z6464,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R Z2222 u99 99),Z7448,(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R Z3182 u64 64)⟩,⟨⟨Z700,(R Z4786 u8 8),Z700,Z700⟩,⟨(R u91 Z1426 91),Z6663,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2395,Z7692,Z2395,Z2395⟩,Z3403⟩,⟨⟨Z823,Z5953,Z823,Z823⟩,⟨Z1606,Z6858,Z1606,Z1606⟩,Z2577,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z5996 u99 99),Z894,Z894⟩,⟨Z1649,Z6938,Z1649,Z1649⟩,(R (R u116 Z2696 116) u120 120)⟩,⟨⟨Z391,(R (R Z3992 u8 8) u86 86),Z391,Z391⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z6311,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z7344 u99 99),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z600 108),Z4472,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1344,Z6522,Z1344,Z1344⟩,⟨(R u37 Z2287 37),(R Z7513 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3237 u55 55)⟩,⟨⟨(R u7 Z726 7),(R (R Z4859 u8 8) u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1507,Z6771,Z1507,Z1507⟩,⟨Z2450,Z7756,Z2450,Z2450⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u86 86),Z6047,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6976,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,Z2768⟩,⟨⟨(R u1 Z417 1),(R Z4064 u86 86),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6361,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2117,Z7374,Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z639 u5 5),(R (R Z4580 u36 36) u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),Z6558,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2330,Z7543,Z2330,Z2330⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z763,Z5066,Z763,Z763⟩,⟨Z1533,(R Z6797 u99 99),Z1533,Z1533⟩,(R u128 Z2475 128),Z3572⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3830,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z985,Z6070,Z985,Z985⟩,⟨(R u116 Z1860 116),(R Z7004 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨(R u74 Z507 74),(R Z4276 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1216,Z6389,Z1216,Z1216⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7428,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z674,(R Z4752 u8 8),Z674,Z674⟩,⟨(R u27 Z1397 27),Z6606,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2376,(R Z7654 u99 99),Z2376,Z2376⟩,Z3373⟩,⟨⟨(R Z801 u8 8),(R (R Z5273 u36 36) u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6834,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2541,Z3633⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3868,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1022 116),Z6264,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1934 101),Z7304,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z555 91),(R Z4352 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1254,Z6473,Z1254,Z1254⟩,⟨(R u108 Z2256 108),(R Z7456 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u74 Z704 74),(R (R Z4800 u8 8) u86 86),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1469 u21 21),Z6716,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2406 u39 39),(R Z7700 u99 99),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3437⟩,⟨⟨Z827,Z5966,Z827,Z827⟩,⟨(R Z1628 u64 64),Z6875,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u116 Z2581 116),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u2 2),Z6000,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1653,Z6947,Z1653,Z1653⟩,(R u37 Z2706 37)⟩,⟨⟨Z395,(R Z4008 u8 8),Z395,Z395⟩,⟨Z1108,(R Z6316 u99 99),Z1108,Z1108⟩,⟨(R Z2058 u120 120),Z7350,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z605 74),Z4512,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1351,(R Z6534 u99 99),Z1351,Z1351⟩,⟨(R u37 Z2296 37),Z7519,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨(R u7 Z733 7),(R (R (R Z4865 u8 8) u36 36) u124 124),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1513,Z6779,Z1513,Z1513⟩,⟨(R u108 Z2462 108),(R Z7773 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3509⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R Z935 u86 86),Z6056,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1761,(R Z6983 u99 99),Z1761,Z1761⟩,(R Z2778 u38 38)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4116,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u119 Z1181 119),(R Z6365 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7399,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z644 u5 5),Z4644,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1382 91),(R Z6571 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,Z7633,Z2345,Z2345⟩,Z3321⟩,⟨⟨(R Z774 u71 71),(R Z5078 u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1542,Z6803,Z1542,Z1542⟩,(R u108 Z2479 108),Z3579⟩⟩,⟨⟨⟨Z173,Z3840,Z173,Z173⟩,⟨Z1000,Z6080,Z1000,Z1000⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7013,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2875⟩,⟨⟨(R u74 Z511 74),Z4296,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1225 u8 8),Z6449,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u74 Z2163 74),(R Z7435 u99 99),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3144 121)⟩,⟨⟨Z681,(R (R Z4765 u8 8) u124 124),Z681,Z681⟩,⟨(R u27 Z1401 27),Z6611,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2380,Z7662,Z2380,Z2380⟩,Z3380⟩,⟨⟨Z811,(R (R Z5454 u36 36) u86 86),Z811,Z811⟩,⟨(R u91 Z1585 91),Z6842,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2559,Z3641⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,⟨(R u116 Z1028 116),Z6293,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1938 101),(R Z7311 u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z565,(R Z4384 u36 36),Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6496,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2267 108),Z7465,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u74 Z708 74),(R (R Z4804 u8 8) u86 86),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1477,Z6721,Z1477,Z1477⟩,⟨Z2424,Z7709,Z2424,Z2424⟩,Z3445⟩,⟨⟨(R u1 Z833 1),Z5972,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1632 u64 64),Z6921,(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2587,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z909 u2 2),Z6009,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6951,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2754⟩,⟨⟨Z399,(R Z4024 u8 8),Z399,Z399⟩,⟨Z1112,Z6328,Z1112,Z1112⟩,⟨(R Z2062 u120 120),Z7357,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z609 108),(R Z4540 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1362 27),Z6539,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2311 101),Z7526,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u7 Z742 7),(R (R Z4886 u8 8) u124 124),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1520,(R Z6784 u99 99),Z1520,Z1520⟩,⟨(R u108 Z2466 108),Z7803,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3539⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3813,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z964 91),Z6062,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6989,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R (R (R Z2801 u86 86) u117 117) u120 120)⟩,⟨⟨(R u74 Z488 74),(R Z4152 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1201,Z6369,Z1201,Z1201⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7403,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨(R u91 Z1387 91),(R Z6580 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z7638,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3337⟩,⟨⟨Z778,(R (R Z5153 u36 36) u120 120),Z778,Z778⟩,⟨(R Z1552 u86 86),Z6821,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u57 Z2490 57),Z3599⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨(R Z1011 u52 52),Z6233,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1890 101),Z7293,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z524 27),(R Z4316 u86 86),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1235,(R Z6459 u99 99),Z1235,Z1235⟩,⟨(R Z2193 u44 44),Z7441,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3166⟩,⟨⟨Z691,(R Z4776 u8 8),Z691,Z691⟩,⟨(R u91 Z1421 91),Z6620,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2386,Z7679,Z2386,Z2386⟩,Z3386⟩,⟨⟨Z818,(R Z5710 u36 36),Z818,Z818⟩,⟨(R u91 Z1592 91),(R Z6850 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2563 u52 52),Z3651⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3883,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1032,Z6301,Z1032,Z1032⟩,⟨Z1957,Z7317,Z1957,Z1957⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4428,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6502,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7501,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 Z3200 128)⟩,⟨⟨Z712,(R (R Z4811 u8 8) u86 86),Z712,Z712⟩,⟨(R u85 Z1487 85),Z6726,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,(R Z7733 u99 99),Z2431,Z2431⟩,Z3463⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5976,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u128 Z1641 128),Z6926,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u119 (R u116 Z2621 116) 119),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37674 ok37674)
